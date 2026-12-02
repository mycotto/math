/-
A Pell-equation proof of three corrected identities of Dement. Manuscript: https://doi.org/10.5281/zenodo.24727930. Corrected identities, not the uncorrected conjunction.
Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# The three corrected identities associated with OEIS A007655

These are the offset-corrected statements, not the original conjunction in
`OMA.S_oeis_a007655.main`, which has a merged disproof (#43594).
The four OEIS sequences below use exactly the definitions given in the
Left to Solve statement (#35969).
-/

namespace DementCorrected

def IsA007654 (k : ℕ) : Prop := 12 ∣ k * (k + 1) ∧ IsSquare (k * (k + 1) / 12)
noncomputable def A007654 (n : ℕ) : ℕ := Nat.nth IsA007654 (n - 1)
noncomputable def A007655 (n : ℕ) : ℕ := Nat.sqrt (A007654 n * (A007654 n + 1) / 12)
def IsA046184 (m : ℕ) : Prop := 1 ≤ m ∧ IsSquare (m * (3 * m - 2))
noncomputable def A046184 (n : ℕ) : ℕ := Nat.nth IsA046184 (n - 1)
def IsA055793 (k : ℕ) : Prop := IsSquare k ∧ IsSquare (k / 3)
noncomputable def A055793 (n : ℕ) : ℕ := Nat.nth IsA055793 (n - 1)
noncomputable def A098301 (n : ℕ) : ℤ :=
  ((Polynomial.Chebyshev.T ℤ (n : ℤ)).eval 7 - 1) / 6

open Pell.Solution₁

private def a : Pell.Solution₁ 3 := Pell.Solution₁.mk 2 1 (by norm_num)
private def X (n : ℕ) : ℤ := (a ^ n).x
private def Y (n : ℕ) : ℤ := (a ^ n).y

private lemma fundamental : Pell.IsFundamental a := by
  change 1 < (2 : ℤ) ∧ 0 < (1 : ℤ) ∧ ∀ {b : Pell.Solution₁ 3}, 1 < b.x → 2 ≤ b.x
  exact ⟨by decide, by decide, fun h => by omega⟩

private lemma Xpos (n : ℕ) : 0 < X n := x_pow_pos fundamental.x_pos _
private lemma Ynonneg (n : ℕ) : 0 ≤ Y n := by
  cases n with
  | zero => simp [Y]
  | succ n => exact (y_pow_succ_pos fundamental.x_pos fundamental.2.1 _).le

private lemma pell (n : ℕ) : X n ^ 2 - 3 * Y n ^ 2 = 1 :=
  (a ^ n).prop

private lemma step (n : ℕ) :
    X (n + 1) = 2 * X n + 3 * Y n ∧
    Y (n + 1) = X n + 2 * Y n := by
  simp only [X, Y, pow_succ, x_mul, y_mul, a, x_mk, y_mk]
  constructor <;> ring

private lemma step2 (n : ℕ) :
    X (n + 2) = 7 * X n + 12 * Y n ∧
    Y (n + 2) = 4 * X n + 7 * Y n := by
  have h := step n
  have hh := step (n+1)
  constructor <;> linarith [h.1, h.2, hh.1, hh.2]

private lemma double (n : ℕ) :
    X (2*n) = X n ^ 2 + 3 * Y n ^ 2 ∧ Y (2*n) = 2*X n*Y n := by
  rw [two_mul]
  simp only [X, Y, pow_add, x_mul, y_mul]
  constructor <;> ring

private lemma Xmono : StrictMono X := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := (step n).1
  linarith [Xpos n, Ynonneg n]

private lemma parity_even (n : ℕ) : X (2*n) % 2 = 1 ∧ Y (2*n) % 4 = 0 := by
  induction n with
  | zero => norm_num [X,Y]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega]
    have h := step2 (2*n)
    omega

private lemma parity_odd (n : ℕ) : X (2*n+1) % 2 = 0 := by
  have h := parity_even n
  have hh := step (2*n)
  omega

private lemma mod3_even (n : ℕ) : X (2*n) % 3 = 1 := by
  induction n with
  | zero => norm_num [X]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega]
    have h := (step2 (2*n)).1
    omega

private lemma mod3_odd (n : ℕ) : X (2*n+1) % 3 = 2 := by
  have h := mod3_even n
  have hh := (step (2*n)).1
  omega

private lemma represent {x y : ℤ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x^2 - 3*y^2 = 1) : ∃ n : ℕ, x = X n ∧ y = Y n := by
  let b := Pell.Solution₁.mk x y h
  obtain ⟨n, hn⟩ := fundamental.eq_pow_of_nonneg (a := b) hx hy
  exact ⟨n, congrArg Pell.Solution₁.x hn, congrArg Pell.Solution₁.y hn⟩

private lemma nth_eq_enum {p : ℕ → Prop} {f : ℕ → ℕ}
    (hmono : StrictMono f) (hrange : ∀ k, p k ↔ ∃ n, f n = k) (n : ℕ) :
    Nat.nth p n = f n := by
  have hr : Set.range f = Set.ofPred p := by
    ext z
    exact (hrange z).symm
  have hi : (Set.ofPred p).Infinite := hr ▸ Set.infinite_range_of_injective hmono.injective
  have hn : n ∈ { j : ℕ | ∀ hf : Set.Finite (Set.ofPred p), j < hf.toFinset.card } :=
    fun hf => (hi hf).elim
  apply Eq.symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := p) f _ _ (hmono.strictMonoOn _) hn
  · intro k hk
    obtain ⟨j,hj⟩ := (hrange k).1 hk
    exact ⟨j, fun hf => (hi hf).elim, hj⟩
  · intro j hj
    exact (hrange _).2 ⟨j,rfl⟩

private def enum654 (n : ℕ) : ℕ := ((X (2*n) - 1) / 2).toNat
private def enum184 (n : ℕ) : ℕ := ((X (2*n+1) + 1) / 3).toNat
private def enum793 (n : ℕ) : ℕ := if n = 0 then 0 else (X (n-1)).toNat ^ 2

private lemma enum654_eq (n : ℕ) : 2*(enum654 n : ℤ)+1 = X (2*n) := by
  unfold enum654
  have hp := Xpos (2*n)
  have hm := (parity_even n).1
  rw [Int.toNat_of_nonneg (by omega)]
  omega

private lemma enum184_eq (n : ℕ) : 3*(enum184 n : ℤ)-1 = X (2*n+1) := by
  unfold enum184
  have hp := Xpos (2*n+1)
  have hm := mod3_odd n
  rw [Int.toNat_of_nonneg (by omega)]
  omega

private lemma mono654 : StrictMono enum654 := by
  intro i j h
  have e₁ := enum654_eq i
  have e₂ := enum654_eq j
  have hm : X (2*i) < X (2*j) := Xmono (by omega)
  omega

private lemma mono184 : StrictMono enum184 := by
  intro i j h
  have e₁ := enum184_eq i
  have e₂ := enum184_eq j
  have hm : X (2*i+1) < X (2*j+1) := Xmono (by omega)
  omega

private lemma mono793 : StrictMono enum793 := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero =>
    have hx : X 0 = 1 := by simp [X]
    simp [enum793,hx]
  | succ i =>
    simp only [enum793, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    have h : X i < X (i+1) := Xmono (Nat.lt_succ_self _)
    have e₁ := Int.toNat_of_nonneg (Xpos i).le
    have e₂ := Int.toNat_of_nonneg (Xpos (i+1)).le
    have hn : (X i).toNat < (X (i+1)).toNat := by
      exact_mod_cast (show ((X i).toNat : ℤ) < ((X (i+1)).toNat : ℤ) by rwa [e₁,e₂])
    exact Nat.pow_lt_pow_left hn (by decide)

private lemma range654 (k : ℕ) : IsA007654 k ↔ ∃ n, enum654 n = k := by
  constructor
  · rintro ⟨hd, ⟨q,hq⟩⟩
    have he := Nat.div_mul_cancel hd
    rw [hq] at he
    have hi : ((k : ℤ) * (k+1)) = 12 * (q : ℤ)^2 := by exact_mod_cast (show k * (k+1) = 12*q^2 by nlinarith)
    obtain ⟨n,hx,hy⟩ := represent (x := 2*(k:ℤ)+1) (y := 4*(q:ℤ)) (by positivity) (by positivity) (by nlinarith [hi])
    have hn : n = 2*(n/2) := by
      by_contra hf
      have hn' : n = 2*(n/2)+1 := by omega
      have hpar := parity_odd (n/2)
      rw [← hn',← hx] at hpar
      omega
    refine ⟨n/2, ?_⟩
    have hh := enum654_eq (n/2)
    rw [← hn,← hx] at hh
    omega
  · rintro ⟨n,rfl⟩
    have hr := (parity_even n).2
    have hy := Ynonneg (2*n)
    let q := (Y (2*n) / 4).toNat
    have hq : Y (2*n) = 4*(q:ℤ) := by
      dsimp [q]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have hp := pell (2*n)
    rw [← enum654_eq n,hq] at hp
    have hi : (enum654 n : ℤ) * (enum654 n + 1) = 12*(q:ℤ)^2 := by nlinarith
    have hn : enum654 n * (enum654 n+1) = 12*q^2 := by exact_mod_cast hi
    refine ⟨⟨q^2,hn⟩,⟨q,?_⟩⟩
    rw [hn,pow_two]
    omega

private lemma range184 (k : ℕ) : IsA046184 k ↔ ∃ n, enum184 n = k := by
  constructor
  · rintro ⟨hk,⟨q,hq⟩⟩
    have hsub : 2 ≤ 3*k := by omega
    have hi : (k : ℤ) * (3*k-2) = (q : ℤ)^2 := by
      have he : (k : ℤ) * ((3*k-2 : ℕ) : ℤ) = (q : ℤ)*(q : ℤ) := by exact_mod_cast hq
      push_cast [Nat.cast_sub hsub] at he
      nlinarith
    obtain ⟨n,hx,hy⟩ := represent (x:=3*(k:ℤ)-1) (y:=q) (by omega) (by positivity) (by nlinarith [hi])
    have hn : n = 2*(n/2)+1 := by
      by_contra hf
      have hn' : n = 2*(n/2) := by omega
      have hpar := mod3_even (n/2)
      rw [← hn',← hx] at hpar
      omega
    refine ⟨n/2, ?_⟩
    have hh := enum184_eq (n/2)
    rw [← hn,← hx] at hh
    omega
  · rintro ⟨n,rfl⟩
    have hx := Xpos (2*n+1)
    have e := enum184_eq n
    have hk : 1 ≤ enum184 n := by omega
    have hsub : 2 ≤ 3*enum184 n := by omega
    let q := (Y (2*n+1)).toNat
    have hq : (q:ℤ) = Y (2*n+1) := Int.toNat_of_nonneg (Ynonneg _)
    have hp := pell (2*n+1)
    rw [← e,← hq] at hp
    refine ⟨hk,⟨q,?_⟩⟩
    have hi : (enum184 n : ℤ) * (3*enum184 n-2) = (q:ℤ)*(q:ℤ) := by nlinarith
    have he : (enum184 n : ℤ) * ((3*enum184 n-2 : ℕ) : ℤ) = (q : ℤ)*(q : ℤ) := by
      push_cast [Nat.cast_sub hsub]
      exact hi
    exact_mod_cast he

private lemma square_mod3 (a : ℕ) : a*a % 3 = 0 ∨ a*a % 3 = 1 := by
  rw [Nat.mul_mod]
  have h : a % 3 < 3 := Nat.mod_lt _ (by decide)
  have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> norm_num [hm]

private lemma range793 (k : ℕ) : IsA055793 k ↔ ∃ n, enum793 n = k := by
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨y,hy⟩⟩
    rcases eq_zero_or_pos x with rfl | hx
    · exact ⟨0,by simp [enum793]⟩
    have hm := square_mod3 x
    have hdiv : x*x = 3*(y*y) + x*x%3 := by omega
    have hh : x*x = 3*(y*y)+1 := by
      rcases hm with hm|hm
      · exfalso
        -- Divisibility descent on the first coordinate.
        have no : ∀ z : ℕ, 0 < z → ∀ w : ℕ, z*z ≠ 3*(w*w) := by
          intro z
          induction z using Nat.strong_induction_on with
          | h z ih =>
            intro hz w he
            have hz3 : 3 ∣ z := by
              have h' : 3 ∣ z*z := by exact ⟨w*w,he⟩
              exact ((show Nat.Prime 3 by decide).dvd_mul.mp h').elim id id
            obtain ⟨u,hu⟩ := hz3
            have huw : w*w = 3*(u*u) := by
              rw [hu] at he
              nlinarith [he]
            have hw3 : 3 ∣ w := by
              have h' : 3 ∣ w*w := ⟨u*u,huw⟩
              exact ((show Nat.Prime 3 by decide).dvd_mul.mp h').elim id id
            obtain ⟨v,hv⟩ := hw3
            have heu : u*u = 3*(v*v) := by rw [hv] at huw; nlinarith [huw]
            exact ih u (by omega) (by omega) v heu
        exact no x hx y (by omega)
      · omega
    obtain ⟨n,hx',hy'⟩ := represent (x:=x) (y:=y) (by exact_mod_cast hx) (by positivity) (by
      have hI : (x:ℤ)*(x:ℤ) = 3*((y:ℤ)*(y:ℤ))+1 := by exact_mod_cast hh
      nlinarith)
    refine ⟨n+1,?_⟩
    simp [enum793, ← hx', pow_two]
  · rintro ⟨n,rfl⟩
    cases n with
    | zero => exact ⟨⟨0,by simp [enum793]⟩,⟨0,by simp [enum793]⟩⟩
    | succ n =>
      have hp := pell n
      have hx := Xpos n
      have hy := Ynonneg n
      let u := (X n).toNat
      let v := (Y n).toNat
      have e₁ : (u:ℤ) = X n := Int.toNat_of_nonneg hx.le
      have e₂ : (v:ℤ) = Y n := Int.toNat_of_nonneg hy
      rw [←e₁,←e₂] at hp
      have hi : (u:ℤ)^2 = 3*(v:ℤ)^2+1 := by linarith
      have hn : u^2 = 3*v^2+1 := by exact_mod_cast hi
      simp only [enum793,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      refine ⟨⟨u,by simp [u,pow_two]⟩,⟨v,?_⟩⟩
      change u^2/3 = v*v
      rw [hn]
      simp only [pow_two]
      omega

private lemma A007655_formula (n : ℕ) : 4 * (A007655 (n+1) : ℤ) = Y (2*n) := by
  have ha : A007654 (n+1) = enum654 n := by
    simpa [A007654] using nth_eq_enum mono654 range654 n
  rw [A007655,ha]
  let q := (Y (2*n)/4).toNat
  have hq : Y (2*n) = 4*(q:ℤ) := by
    have hmod := (parity_even n).2
    have hy := Ynonneg (2*n)
    dsimp [q]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hp := pell (2*n)
  rw [←enum654_eq n,hq] at hp
  have hi : (enum654 n : ℤ) * (enum654 n + 1) = 12*(q:ℤ)^2 := by nlinarith
  have hn : enum654 n * (enum654 n+1) = 12*q^2 := by exact_mod_cast hi
  have hd : 12*q^2/12 = q^2 := by omega
  rw [hn,hd,Nat.sqrt_eq', hq]

private lemma bformula (n : ℕ) (_hn : 1 ≤ n) :
    3 * (A046184 n : ℤ) - 1 = X (2*(n-1)+1) := by
  rw [A046184,nth_eq_enum mono184 range184]
  exact enum184_eq _

private lemma cformula (n : ℕ) : (A055793 (n+2) : ℤ) = X n ^ 2 := by
  rw [A055793,nth_eq_enum mono793 range793]
  simp only [show n+2-1=n+1 by omega,enum793,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,
    Nat.cast_pow, Int.toNat_of_nonneg (Xpos n).le]

private noncomputable def cheb (n : ℕ) : ℤ := (Polynomial.Chebyshev.T ℤ (n:ℤ)).eval 7

private lemma cheb_step (n : ℕ) : cheb (n+2) = 14*cheb (n+1) - cheb n := by
  simp only [cheb, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Polynomial.Chebyshev.T_add_two,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  norm_num

private lemma cheb_even (n : ℕ) : cheb n = X (2*n) := by
  have hstep (m : ℕ) : X (2*(m+2)) = 14*X (2*(m+1))-X (2*m) := by
    have h₁ := step2 (2*m)
    have h₂ := step2 (2*m+2)
    rw [show 2*(m+2)=2*m+2+2 by omega, show 2*(m+1)=2*m+2 by omega]
    linarith [h₁.1,h₁.2,h₂.1]
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb,X]
  | one => norm_num [cheb,X,a,pow_two,x_mul,y_mul]
  | more n ih ih' => rw [cheb_step,ih,ih',hstep]

private lemma dformula (n : ℕ) : A098301 n = Y n ^ 2 := by
  change (cheb n - 1)/6 = _
  rw [cheb_even,(double n).1]
  have h := pell n
  have h' : X n ^ 2 + 3 * Y n ^ 2 - 1 = 6 * (Y n ^ 2) := by linarith
  rw [h']
  omega

/-- All three identities, with the corrected offsets of A098301. -/
theorem corrected (n : ℕ) (hn : 1 ≤ n) :
    (4 * (A007655 (n + 1) : ℤ) + A046184 n = A055793 (n + 2) + A098301 n) ∧
    (4 * (A007655 (n + 1) : ℤ) + A098301 n + A055793 (n + 2) = A046184 (n + 1)) ∧
    ((4 * (A007655 (n + 1) : ℤ)) ^ 2 = A098301 (2*n)) := by
  rw [A007655_formula, cformula, dformula, dformula]
  have hP := pell n
  have hD := double n
  have hB₁ := bformula n hn
  have hB₂ := bformula (n+1) (by omega)
  have hp : (a ^ (2*(n-1)+1)) = a ^ (2*n) * a⁻¹ := by
    conv_rhs => rw [← show 2*(n-1)+1+1=2*n by omega,pow_succ,mul_assoc,mul_inv_cancel,mul_one]
  have hminus : X (2*(n-1)+1) = 2 * X (2*n) - 3 * Y (2*n) := by
    unfold X Y
    rw [hp,x_mul,x_inv,y_inv]
    simp only [a,x_mk,y_mk]
    ring
  rw [hminus] at hB₁
  rw [show 2*(n+1-1)+1=2*n+1 by omega,(step (2*n)).1] at hB₂
  refine ⟨?_,?_,rfl⟩ <;> nlinarith [hP,hD.1,hD.2,hB₁,hB₂]

#print axioms corrected

end DementCorrected
