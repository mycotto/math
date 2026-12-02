/-
An F₂ counterexample to the de Seguins Pazzis reversibility conjecture. Manuscript: https://doi.org/10.5281/zenodo.24725453, §§1–3. This verifies the original full-linear-group conjecture’s negation over F₂, not the F₃ or six-periodic presentation.
Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
F₂ Laurent-polynomial counterexample, mycotto, Zenodo 24725453, §§1–3.
Original question: de Seguins Pazzis, Conjecture 2 (as quoted in
Pham The Nhan, arXiv:2611.31887v1, §1).
This is an uncompiled candidate: the group quantifiers are over ALL F₂-linear
self-equivalences, with no triangular or Laurent-linearity assumption.
The commutant proof below uses a two-sided support-bound recurrence instead
of the local-field/Galois proof in the manuscript.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4000

noncomputable section
namespace F2Reversibility

open LaurentPolynomial
abbrev F := ZMod 2
abbrev R := LaurentPolynomial F
abbrev V := R × R

def x : R := T 1
def xi : R := T (-1)
def p : R := 1 + x
def r : R := 1 + x + x^2
def s : R := 1 + x^3 + x^4
def q : R := x + x^3 + x^4
def g : R := 1 + x^2 + x^3

lemma two_R : (2 : R) = 0 := by
  have hf : (2 : F) = 0 := by decide
  have h2 : LaurentPolynomial.C (2 : F) = (2 : R) := map_ofNat _ 2
  rw [← h2, hf, map_zero]

lemma add_self_R (a : R) : a + a = 0 := by
  rw [← two_mul, two_R, zero_mul]

lemma neg_R (a : R) : -a = a := by
  calc
    -a = -a + (a+a) := by rw [add_self_R, add_zero]
    _ = a := by abel

lemma x_xi : x * xi = 1 := by
  rw [x, xi, ← LaurentPolynomial.T_add]
  change (T 0 : R) = 1
  exact LaurentPolynomial.T_zero

lemma q_ps : p + s = q := by
  unfold p s q
  linear_combination two_R

lemma det_A : p*s + x*r^2 = 1 := by
  unfold p s r
  linear_combination (x + x^2 + 2*x^3 + 2*x^4 + x^5) * two_R

lemma bezout_r : q = (x^2+1)*r+1 := by
  unfold q r
  linear_combination -(x^2 + 1) * two_R

lemma q_xg : q = x*g := by
  unfold q g
  ring

lemma x_ne : x ≠ 0 := by
  intro h
  have hh := congrArg (fun f : R => f.coeff (1 : ℤ)) h
  simpa [x] using hh

lemma r_ne : r ≠ 0 := by
  intro h
  have hh := congrArg (fun f : R => f.coeff (0 : ℤ)) h
  simpa [r, x, LaurentPolynomial.T_pow] using hh

/-! Finite Laurent support.  Bound ε f B means all nonzero coefficients
have ε times their exponent ≤ B. ε=1 is an upper degree bound and ε=-1
is a lower degree bound with the sign reversed. -/

def Bound (e : ℤ) (f : R) (B : ℤ) : Prop :=
  ∀ i : ℤ, B < e*i → f.coeff i = 0

def Peak (e : ℤ) (f : R) (i : ℤ) : Prop :=
  Bound e f (e*i) ∧ f.coeff i ≠ 0

lemma bound_zero (e B : ℤ) : Bound e 0 B := by
  intro i hi; simp

lemma bound_mono {e B D : ℤ} {f : R} (h : Bound e f B) (hBD : B ≤ D) :
    Bound e f D := by
  intro i hi; exact h i (lt_of_le_of_lt hBD hi)

lemma bound_add {e B D : ℤ} {f h : R} (hf : Bound e f B) (hh : Bound e h D) :
    Bound e (f+h) (max B D) := by
  intro i hi
  simp [hf i (lt_of_le_of_lt (le_max_left _ _) hi),
    hh i (lt_of_le_of_lt (le_max_right _ _) hi)]

lemma bound_add_same {e B : ℤ} {f h : R} (hf : Bound e f B) (hh : Bound e h B) :
    Bound e (f+h) B := by simpa using bound_add hf hh

lemma bound_neg {e B : ℤ} {f : R} (h : Bound e f B) : Bound e (-f) B := by
  simpa only [neg_R] using h

lemma bound_T (e i : ℤ) : Bound e (T i) (e*i) := by
  intro k hk
  have hki : k ≠ i := by intro h; subst k; exact (lt_irrefl _) hk
  simp [LaurentPolynomial.T_apply, Ne.symm hki]

lemma peak_T (e i : ℤ) : Peak e (T i) i := by
  exact ⟨bound_T e i, by simp⟩

lemma support_bound {e B : ℤ} {f : R} (h : Bound e f B)
    {i : ℤ} (hi : i ∈ f.coeff.support) : e*i ≤ B := by
  by_contra! hn
  exact (Finsupp.mem_support_iff.mp hi) (h i hn)

lemma coeff_bound {e B i : ℤ} {f : R} (h : Bound e f B)
    (hi : f.coeff i ≠ 0) : e*i ≤ B := by
  by_contra! hn
  exact hi (h i hn)

lemma bound_mul {e B D : ℤ} {f h : R} (hf : Bound e f B) (hh : Bound e h D) :
    Bound e (f*h) (B+D) := by
  classical
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have h1 := support_bound hf hi
  have h2 := support_bound hh hj
  have hij : i+j ≠ k := by
    intro heq
    have h3 : e*k = e*i+e*j := by rw [← heq, mul_add]
    linarith
  simp [hij]

lemma peak_mul {e i j : ℤ} (he : e ≠ 0) {f h : R}
    (hf : Peak e f i) (hh : Peak e h j) : Peak e (f*h) (i+j) := by
  classical
  refine ⟨?_, ?_⟩
  · simpa only [mul_add] using bound_mul hf.1 hh.1
  have hcoeff : (f*h).coeff (i+j) = f.coeff i * h.coeff j := by
    rw [AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    rw [Finset.sum_eq_single i]
    · dsimp only
      rw [Finset.sum_eq_single j]
      · simp
      · intro k hk hkj
        have hne : i+k ≠ i+j := by omega
        simp [hne]
      · intro hj0
        exact (hj0 (Finsupp.mem_support_iff.mpr hh.2)).elim
    · intro k hk hki
      apply Finset.sum_eq_zero
      intro l hl
      have hk' := support_bound hf.1 hk
      have hl' := support_bound hh.1 hl
      have hne : k+l ≠ i+j := by
        intro heq
        have hsum : e*k+e*l = e*i+e*j := by rw [← mul_add, heq, mul_add]
        have hek : e*k = e*i := by linarith
        exact hki (mul_left_cancel₀ he hek)
      simp [hne]
    · intro hi0
      exact (hi0 (Finsupp.mem_support_iff.mpr hf.2)).elim
  rw [hcoeff]
  exact mul_ne_zero hf.2 hh.2

lemma peak_add_of_lt {e i B : ℤ} {f h : R} (hf : Peak e f i)
    (hh : Bound e h B) (hB : B < e*i) : Peak e (f+h) i := by
  refine ⟨bound_add_same hf.1 (bound_mono hh hB.le), ?_⟩
  simpa [hh i hB] using hf.2

lemma peak_unique {e i j : ℤ} (he : e ≠ 0) {f : R}
    (hi : Peak e f i) (hj : Peak e f j) : i=j := by
  apply mul_left_cancel₀ he
  exact le_antisymm (coeff_bound hj.1 hi.2) (coeff_bound hi.1 hj.2)

lemma exists_peak (e : ℤ) (he : e=1 ∨ e= -1) (f : R) (hf : f≠0) :
    ∃ i : ℤ, Peak e f i := by
  classical
  have hs : f.coeff.support.Nonempty := by
    by_contra h
    apply hf
    apply LaurentPolynomial.ext
    intro i
    have hnot : i ∉ f.coeff.support := by
      intro hi; exact h ⟨i,hi⟩
    simpa using Finsupp.notMem_support_iff.mp hnot
  rcases he with rfl | rfl
  · let i := f.coeff.support.max' hs
    have hi : i ∈ f.coeff.support := Finset.max'_mem _ _
    refine ⟨i, ?_, Finsupp.mem_support_iff.mp hi⟩
    intro j hj
    by_contra hn
    have hj' : j ≤ i := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hn)
    omega
  · let i := f.coeff.support.min' hs
    have hi : i ∈ f.coeff.support := Finset.min'_mem _ _
    refine ⟨i, ?_, Finsupp.mem_support_iff.mp hi⟩
    intro j hj
    by_contra hn
    have hj' : i ≤ j := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hn)
    omega

lemma exists_bound (e : ℤ) (he : e=1 ∨ e= -1) (f : R) :
    ∃ B : ℤ, Bound e f B := by
  by_cases hf : f=0
  · subst f; exact ⟨0, bound_zero _ _⟩
  · obtain ⟨i,hi⟩ := exists_peak e he f hf
    exact ⟨e*i, hi.1⟩

lemma mul_peak_cancel_bound {e i B : ℤ} (he : e=1 ∨ e= -1)
    {f h : R} (hf : Peak e f i) (hfh : Bound e (f*h) (e*i+B)) : Bound e h B := by
  intro k hk
  by_contra hne
  have hh : h ≠ 0 := by intro hz; subst h; simp at hne
  obtain ⟨j,hj⟩ := exists_peak e he h hh
  have hej : B < e*j := lt_of_lt_of_le hk (coeff_bound hj.1 hne)
  have he0 : e≠0 := by rcases he with rfl|rfl <;> decide
  have hp := peak_mul he0 hf hj
  exact hp.2 (hfh (i+j) (by rw [mul_add]; linarith))

lemma peak_x (e : ℤ) : Peak e x 1 := peak_T e 1

lemma q_low : Peak (-1) q 1 := by
  have h3 : Bound (-1) (x^3) (-3) := by simpa [x] using bound_T (-1) 3
  have h4 : Bound (-1) (x^4) (-4) := by simpa [x] using bound_T (-1) 4
  have h := bound_add h3 h4
  have hp := peak_add_of_lt (peak_x (-1)) h (by decide : max (-3 : ℤ) (-4) < (-1)*1)
  simpa [q, add_assoc] using hp

lemma q_high : Peak 1 q 4 := by
  have h1 : Bound 1 x 1 := by simpa [x] using bound_T 1 1
  have h3 : Bound 1 (x^3) 3 := by simpa [x] using bound_T 1 3
  have h4 : Peak 1 (x^4) 4 := by simpa [x] using peak_T 1 4
  have hp := peak_add_of_lt h4 (bound_add h1 h3) (by decide : max (1 : ℤ) 3 < 1*4)
  simpa [q, add_comm] using hp

lemma g_low : Peak (-1) g 0 := by
  have h0 : Peak (-1) (1:R) 0 := by simpa using peak_T (-1) 0
  have h2 : Bound (-1) (x^2) (-2) := by simpa [x] using bound_T (-1) 2
  have h3 : Bound (-1) (x^3) (-3) := by simpa [x] using bound_T (-1) 3
  have hp := peak_add_of_lt h0 (bound_add h2 h3) (by decide : max (-2 : ℤ) (-3) < (-1)*0)
  simpa [g, add_assoc] using hp

lemma g_high : Peak 1 g 3 := by
  have h0 : Bound 1 (1:R) 0 := by simpa using bound_T 1 0
  have h2 : Bound 1 (x^2) 2 := by simpa [x] using bound_T 1 2
  have h3 : Peak 1 (x^3) 3 := by simpa [x] using peak_T 1 3
  have hp := peak_add_of_lt h3 (bound_add h0 h2) (by decide : max (0 : ℤ) 2 < 1*3)
  simpa [g, add_comm] using hp

lemma g_ne : g ≠ 0 := by
  intro h; exact g_low.2 (by simp [h])

lemma int_chain {P : ℤ → Prop} (h0 : P 0) (hs : ∀ n : ℤ, P n ↔ P (n+1)) :
    ∀ n : ℤ, P n := by
  intro n
  refine Int.induction_on n h0 ?_ ?_
  · intro m hm
    exact (hs m).mp hm
  · intro m hm
    apply (hs (-(m : ℤ)-1)).mpr
    convert hm using 1 <;> omega

/-! Trace recovery on the complete Laurent space, not on a restricted
class of maps. The auxiliary third-order recurrence has polynomial
coefficients of degrees 1,2,3 and its constant coefficient has
lowest exponent zero and highest exponent three. -/

lemma recurrence_bound (c : ℤ → R)
    (hc : ∀ n : ℤ, c (n+3)+(1+x)*c (n+2)+(x+x^2)*c (n+1)+g*c n=0)
    (e d j : ℤ) (he : e=1 ∨ e= -1)
    (h1 : Bound e (1+x) d) (h2 : Bound e (x+x^2) (2*d))
    (hg : Peak e g j) (hj : e*j=3*d) : ∃ B : ℤ, ∀ n : ℤ, Bound e (c n) (B+d*n) := by
  obtain ⟨b0,h0⟩ := exists_bound e he (c 0)
  obtain ⟨b1,hb1⟩ := exists_bound e he (c 1)
  obtain ⟨b2,hb2⟩ := exists_bound e he (c 2)
  let B := max b0 (max (b1-d) (b2-2*d))
  have hB0 : b0 ≤ B := le_max_left _ _
  have hB1 : b1-d ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : b2-2*d ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let P := fun n : ℤ => Bound e (c n) (B+d*n) ∧
    Bound e (c (n+1)) (B+d*(n+1)) ∧ Bound e (c (n+2)) (B+d*(n+2))
  have hP0 : P 0 := by
    dsimp [P]
    refine ⟨bound_mono h0 (by simpa using hB0), bound_mono hb1 ?_, bound_mono hb2 ?_⟩
    · simp <;> omega
    · norm_num <;> omega
  have hstep : ∀ n : ℤ, P n ↔ P (n+1) := by
    intro n
    have hm1 : ∀ (h : Bound e (c (n+2)) (B+d*(n+2))),
        Bound e ((1+x)*c (n+2)) (B+d*(n+3)) := by
      intro h
      convert bound_mul h1 h using 1 <;> ring
    have hm2 : ∀ (h : Bound e (c (n+1)) (B+d*(n+1))),
        Bound e ((x+x^2)*c (n+1)) (B+d*(n+3)) := by
      intro h
      convert bound_mul h2 h using 1 <;> ring
    have hm3 : ∀ (h : Bound e (c n) (B+d*n)),
        Bound e (g*c n) (B+d*(n+3)) := by
      intro h
      have hh := bound_mul hg.1 h
      rw [hj] at hh
      convert hh using 1 <;> ring
    have hback : Bound e (g*c n) (B+d*(n+3)) → Bound e (c n) (B+d*n) := by
      intro h
      apply mul_peak_cancel_bound he hg
      rw [hj]
      convert h using 1 <;> ring
    constructor
    · rintro ⟨ha,hb,hc'⟩
      have hsum := bound_add_same (bound_add_same (hm1 hc') (hm2 hb)) (hm3 ha)
      have hEq : c (n+3) = -(((1+x)*c (n+2)+(x+x^2)*c (n+1))+g*c n) := by
        linear_combination hc n
      have hlast : Bound e (c (n+3)) (B+d*(n+3)) := by rw [hEq]; exact bound_neg hsum
      change Bound e (c (n+1)) (B+d*(n+1)) ∧ Bound e (c (n+1+1)) (B+d*(n+1+1)) ∧ Bound e (c (n+1+2)) (B+d*(n+1+2))
      rw [show n+1+1=n+2 by omega, show n+1+2=n+3 by omega]
      exact ⟨hb,hc',hlast⟩
    · rintro ⟨hb,hc',hd'⟩
      have hc2 : Bound e (c (n+2)) (B+d*(n+2)) := by
        simpa only [show n+1+1=n+2 by omega] using hc'
      have hd3 : Bound e (c (n+3)) (B+d*(n+3)) := by
        simpa only [show n+1+2=n+3 by omega] using hd'
      have hsum := bound_add_same (bound_add_same hd3 (hm1 hc2)) (hm2 hb)
      have hEq : g*c n = -(c (n+3)+(1+x)*c (n+2)+(x+x^2)*c (n+1)) := by
        linear_combination hc n
      have hh : Bound e (g*c n) (B+d*(n+3)) := by rw [hEq]; exact bound_neg hsum
      exact ⟨hback hh, hb, hc2⟩
  exact ⟨B, fun n => (int_chain hP0 hstep n).1⟩

lemma recurrence_zero (c : ℤ → R)
    (hc : ∀ n : ℤ, c (n+3)+(1+x)*c (n+2)+(x+x^2)*c (n+1)+g*c n=0) :
    ∀ n : ℤ, c n=0 := by
  have lo1 : Bound (-1) (1+x) 0 := by
    have ha : Bound (-1) (1:R) 0 := by simpa using bound_T (-1) 0
    exact bound_add_same ha (bound_mono (peak_x (-1)).1 (by decide))
  have lo2 : Bound (-1) (x+x^2) 0 := by
    have ha : Bound (-1) (x^2) (-2) := by simpa [x] using bound_T (-1) 2
    exact bound_add_same (bound_mono (peak_x (-1)).1 (by decide)) (bound_mono ha (by decide))
  have hi1 : Bound 1 (1+x) 1 := by
    have ha : Bound 1 (1:R) 0 := by simpa using bound_T 1 0
    exact bound_add_same (bound_mono ha (by decide)) (peak_x 1).1
  have hi2 : Bound 1 (x+x^2) 2 := by
    have ha : Bound 1 (x^2) 2 := by simpa [x] using bound_T 1 2
    exact bound_add_same (bound_mono (peak_x 1).1 (by decide)) ha
  obtain ⟨L,hL⟩ := recurrence_bound c hc (-1) 0 0 (Or.inr rfl) lo1 (by simpa using lo2) g_low (by decide)
  obtain ⟨H,hH⟩ := recurrence_bound c hc 1 1 3 (Or.inl rfl) hi1 (by simpa using hi2) g_high (by decide)
  let m := -L-H-4
  have hz : ∀ n : ℤ, n ≤ m+2 → c n=0 := by
    intro n hn
    apply LaurentPolynomial.ext
    intro k
    have hL' := hL n
    have hH' := hH n
    simp only [zero_mul, add_zero] at hL'
    simp only [one_mul] at hH'
    by_cases hk : L < -1*k
    · simpa using hL' k hk
    · have hk' : H+n < 1*k := by dsimp [m] at hn; omega
      simpa using hH' k hk'
  let P := fun n : ℤ => c (m+n)=0 ∧ c (m+n+1)=0 ∧ c (m+n+2)=0
  have h0 : P 0 := by
    dsimp [P]; exact ⟨hz _ (by omega), hz _ (by omega), hz _ (by omega)⟩
  have hs : ∀ n : ℤ, P n ↔ P (n+1) := by
    intro n
    constructor
    · rintro ⟨ha,hb,hd⟩
      have h := hc (m+n)
      rw [ha,hb,hd] at h
      simp at h
      change c (m+(n+1))=0 ∧ c (m+(n+1)+1)=0 ∧ c (m+(n+1)+2)=0
      rw [show m+(n+1)=m+n+1 by omega, show m+n+1+1=m+n+2 by omega, show m+n+1+2=m+n+3 by omega]
      exact ⟨hb,hd,h⟩
    · rintro ⟨hb,hd,hf⟩
      have hb' : c (m+n+1)=0 := by simpa only [show m+(n+1)=m+n+1 by omega] using hb
      have hd' : c (m+n+2)=0 := by simpa only [show m+(n+1)+1=m+n+2 by omega] using hd
      have hf' : c (m+n+3)=0 := by simpa only [show m+(n+1)+2=m+n+3 by omega] using hf
      have h := hc (m+n)
      rw [hb',hd',hf'] at h
      simp only [mul_zero, add_zero, zero_add] at h
      exact ⟨(mul_eq_zero.mp h).resolve_left g_ne, hb',hd'⟩
  intro n
  have h := (int_chain h0 hs (n-m)).1
  simpa only [show m+(n-m)=n by omega] using h

lemma trace_scalar (M : R →ₗ[F] R) (hM : ∀ u : R, M (q*u)=q*M u) :
    ∀ u : R, M u=u*M 1 := by
  let b := fun n : ℤ => M (T n)
  have hb : ∀ n : ℤ, b (n+4)+b (n+3)+b (n+1)=q*b n := by
    intro n
    have h : q*(T n : R) = T (n+4)+T (n+3)+T (n+1) := by
      unfold q x
      rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, add_mul, add_mul]
      rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      rw [show (3 : ℕ) * (1 : ℤ) + n = n+3 by omega,
        show (4 : ℕ) * (1 : ℤ) + n = n+4 by omega,
        show (1 : ℤ) + n = n+1 by omega]
      abel
    calc
      b (n+4)+b (n+3)+b (n+1) = M (T (n+4)+T (n+3)+T (n+1)) := by simp [b]
      _ = M (q*T n) := by rw [h]
      _ = q*b n := hM _
  let c := fun n : ℤ => b (n+1)-x*b n
  have hc : ∀ n : ℤ, c (n+3)+(1+x)*c (n+2)+(x+x^2)*c (n+1)+g*c n=0 := by
    intro n
    dsimp [c]
    rw [show n+3+1=n+4 by omega, show n+2+1=n+3 by omega, show n+1+1=n+2 by omega]
    unfold g
    have h := hb n
    unfold q at h
    linear_combination h
  have hstep : ∀ n : ℤ, b (n+1)=x*b n := fun n => sub_eq_zero.mp (recurrence_zero c hc n)
  have hT : ∀ n : ℤ, (T (n+1) : R)=x*T n := by
    intro n; rw [x, ← LaurentPolynomial.T_add, add_comm]
  have hform : ∀ n : ℤ, b n=T n*M 1 := by
    apply int_chain
    · simp [b]
    · intro n
      rw [hstep n, hT n, mul_assoc]
      exact ⟨fun h => congrArg (fun z : R => x*z) h, fun h => mul_left_cancel₀ x_ne h⟩
  intro u
  induction u using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp [ha,hb,add_mul]
  | C_mul_T n a =>
    have ha : a=0 ∨ a=1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases ha with rfl|rfl
    · simp
    · simpa [b] using hform n

/-! The norm obstruction, proved by the manuscript's degree descent. -/

def N (a b : R) : R := a^2+q*a*b+b^2

lemma norm_swap (a b : R) : N b a=N a b := by unfold N; ring

lemma norm_step (a b : R) : N b (a+q*b)=N a b := by
  unfold N
  linear_combination (q*b*(a+q*b))*two_R

lemma norm_rewrite (a b : R) : N a b=(a+b)^2+q*(a+b)*b+q*b^2 := by
  unfold N
  linear_combination -(a*b+q*b^2)*two_R

lemma norm_second_low {a b : R} (h : N a b=x) : Peak (-1) b 0 := by
  have he : (-1 : ℤ) ≠ 0 := by decide
  have hb0 : b ≠ 0 := by
    intro hb
    subst b
    have ha : a ≠ 0 := by
      intro ha; subst a; exact x_ne (by simpa [N] using h.symm)
    obtain ⟨k,hk⟩ := exists_peak (-1) (Or.inr rfl) a ha
    have hpk : Peak (-1) (N a 0) (k+k) := by
      simpa [N, pow_two] using peak_mul he hk hk
    rw [h] at hpk
    have hh := peak_unique he hpk (peak_x (-1))
    omega
  obtain ⟨j,hj⟩ := exists_peak (-1) (Or.inr rfl) b hb0
  have hw := peak_mul he q_low (peak_mul he hj hj)
  by_cases hc : a+b=0
  · have hp : Peak (-1) (N a b) (1+(j+j)) := by
      rw [norm_rewrite,hc]
      simpa [pow_two] using hw
    rw [h] at hp
    have hh := peak_unique he hp (peak_x (-1))
    have hj0 : j=0 := by omega
    simpa [hj0] using hj
  · obtain ⟨k,hk⟩ := exists_peak (-1) (Or.inr rfl) (a+b) hc
    have hu := peak_mul he hk hk
    have hv := peak_mul he (peak_mul he q_low hk) hj
    by_cases hl : k ≤ j
    · have hrest := bound_add hv.1 hw.1
      have hlt : max ((-1 : ℤ)*((1+k)+j)) ((-1)*(1+(j+j))) < (-1)*(k+k) := by
        simp only [max_lt_iff]; omega
      have hp := peak_add_of_lt hu hrest hlt
      have hp' : Peak (-1) (N a b) (k+k) := by
        rw [norm_rewrite,pow_two,pow_two]
        simpa only [add_assoc] using hp
      rw [h] at hp'
      have hh := peak_unique he hp' (peak_x (-1))
      omega
    · have hrest := bound_add hu.1 hv.1
      have hlt : max ((-1 : ℤ)*(k+k)) ((-1)*((1+k)+j)) < (-1)*(1+(j+j)) := by
        simp only [max_lt_iff]; omega
      have hp := peak_add_of_lt hw hrest hlt
      have hp' : Peak (-1) (N a b) (1+(j+j)) := by
        rw [norm_rewrite,pow_two,pow_two]
        simpa only [add_comm] using hp
      rw [h] at hp'
      have hh := peak_unique he hp' (peak_x (-1))
      have hj0 : j=0 := by omega
      simpa [hj0] using hj

lemma norm_second_ne {a b : R} (h : N a b=x) : b ≠ 0 := by
  intro hb
  exact (norm_second_low h).2 (by simp [hb])

lemma norm_high_nonneg {a b : R} {i : ℤ} (h : N a b=x) (hi : Peak 1 b i) : 0 ≤ i := by
  have hh := coeff_bound hi.1 (norm_second_low h).2
  omega

lemma norm_no_solution (a b : R) : N a b ≠ x := by
  classical
  intro h
  let P : ℕ → Prop := fun d => ∃ a b : R, N a b=x ∧ Peak 1 b (d : ℤ)
  have hex : ∃ d : ℕ, P d := by
    obtain ⟨i,hi⟩ := exists_peak 1 (Or.inl rfl) b (norm_second_ne h)
    have hi0 := norm_high_nonneg h hi
    refine ⟨i.toNat,a,b,h,?_⟩
    simpa only [Int.toNat_of_nonneg hi0] using hi
  let d := Nat.find hex
  have hd : P d := Nat.find_spec hex
  obtain ⟨u,v,hN,hv⟩ := hd
  have hmin : ∀ (u' v' : R) (i : ℤ), N u' v'=x → Peak 1 v' i → (d : ℤ) ≤ i := by
    intro u' v' i h' hi
    have hi0 := norm_high_nonneg h' hi
    have hiP : P i.toNat := by
      refine ⟨u',v',h',?_⟩
      simpa only [Int.toNat_of_nonneg hi0] using hi
    have hm : d ≤ i.toNat := Nat.find_min' hex hiP
    omega
  let w := u+q*v
  have huN : N v u=x := (norm_swap u v).trans hN
  have hwN : N v w=x := (norm_step u v).trans hN
  obtain ⟨i,hi⟩ := exists_peak 1 (Or.inl rfl) u (norm_second_ne huN)
  obtain ⟨j,hj⟩ := exists_peak 1 (Or.inl rfl) w (norm_second_ne hwN)
  have hdi := hmin v u i huN hi
  have hdj := hmin v w j hwN hj
  have hqv := peak_mul (by decide : (1 : ℤ) ≠ 0) q_high hv
  have heq : q*v=u+w := by
    dsimp [w]
    linear_combination -u*two_R
  have hmax : (d : ℤ)+4 ≤ i ∨ (d : ℤ)+4 ≤ j := by
    by_contra! hh
    have h0u : u.coeff (4+(d : ℤ))=0 := hi.1 _ (by omega)
    have h0w : w.coeff (4+(d : ℤ))=0 := hj.1 _ (by omega)
    exact hqv.2 (by rw [heq]; simp [h0u,h0w])
  have hlarge : 2*(d : ℤ)+4 ≤ i+j := by rcases hmax with hh|hh <;> omega
  have huw := peak_mul (by decide : (1 : ℤ) ≠ 0) hi hj
  have hvv := peak_mul (by decide : (1 : ℤ) ≠ 0) hv hv
  have hp := peak_add_of_lt huw hvv.1 (by omega)
  have hEq : N u v=u*w+v*v := by simp only [N,w]; ring
  have hp' : Peak 1 x (i+j) := by rw [← hN,hEq]; exact hp
  have hh := peak_unique (by decide : (1 : ℤ) ≠ 0) hp' (peak_x 1)
  omega

/-! Explicit automorphisms on the original countably infinite-dimensional
F₂-space. All subsequent maps are F₂-linear, not assumed R-linear. -/

def mat (a b c d : R) : V →ₗ[F] V where
  toFun v := (a*v.1+b*v.2,c*v.1+d*v.2)
  map_add' := by
    intro v w
    apply Prod.ext <;> simp <;> ring
  map_smul' := by
    intro k v
    apply Prod.ext <;> simp [Algebra.smul_def] <;> ring

@[simp] lemma mat_apply (a b c d : R) (v : V) :
    mat a b c d v = (a*v.1+b*v.2,c*v.1+d*v.2) := rfl

def A : V ≃ₗ[F] V where
  toLinearMap := mat p (x*r) r s
  invFun := mat s (x*r) r p
  left_inv v := by
    apply Prod.ext
    · change s*(p*v.1+x*r*v.2)+x*r*(r*v.1+s*v.2)=v.1
      linear_combination v.1*det_A+(s*x*r*v.2)*two_R
    · change r*(p*v.1+x*r*v.2)+p*(r*v.1+s*v.2)=v.2
      linear_combination v.2*det_A+(p*r*v.1)*two_R
  right_inv v := by
    apply Prod.ext
    · change p*(s*v.1+x*r*v.2)+x*r*(r*v.1+p*v.2)=v.1
      linear_combination v.1*det_A+(p*x*r*v.2)*two_R
    · change r*(s*v.1+x*r*v.2)+s*(r*v.1+p*v.2)=v.2
      linear_combination v.2*det_A+(s*r*v.1)*two_R

@[simp] lemma A_apply (v : V) : A v=(p*v.1+x*r*v.2,r*v.1+s*v.2) := rfl
@[simp] lemma A_inv_apply (v : V) : A.symm v=(s*v.1+x*r*v.2,r*v.1+p*v.2) := rfl

def J : V ≃ₗ[F] V where
  toLinearMap := mat 0 x 1 0
  invFun := mat 0 1 xi 0
  left_inv v := by
    apply Prod.ext <;> simp [mat_apply, ← mul_assoc, mul_comm xi x, x_xi]
  right_inv v := by
    apply Prod.ext <;> simp [mat_apply, ← mul_assoc, x_xi]

@[simp] lemma J_apply (v : V) : J v=(x*v.2,v.1) := by
  change (0*v.1+x*v.2,1*v.1+0*v.2) = _
  simp

lemma J_reverses (v : V) : J (A v)=A.symm (J v) := by
  apply Prod.ext <;> simp <;> ring

lemma A_trace (v : V) : A v+A.symm v=(q*v.1,q*v.2) := by
  apply Prod.ext
  · change (p*v.1+x*r*v.2)+(s*v.1+x*r*v.2)=q*v.1
    linear_combination v.1*q_ps+(x*r*v.2)*two_R
  · change (r*v.1+s*v.2)+(r*v.1+p*v.2)=q*v.2
    linear_combination v.2*q_ps+(r*v.1)*two_R

/-- Build scalar coordinate maps of an arbitrary F₂-linear map. -/
def coord (S : V →ₗ[F] V) (i j : Bool) : R →ₗ[F] R :=
  (if i then LinearMap.fst F R R else LinearMap.snd F R R).comp
    (S.comp (if j then LinearMap.inl F R R else LinearMap.inr F R R))

lemma coord_apply (S : V →ₗ[F] V) (i j : Bool) (u : R) :
    coord S i j u = if i then (S (if j then (u,0) else (0,u))).1
                           else (S (if j then (u,0) else (0,u))).2 := by
  cases i <;> cases j <;> rfl

lemma trace_matrix (S : V →ₗ[F] V)
    (h : ∀ v : V, S (q*v.1,q*v.2)=(q*(S v).1,q*(S v).2)) :
    ∃ a b c d : R, ∀ v : V, S v=(a*v.1+b*v.2,c*v.1+d*v.2) := by
  have hcoord : ∀ (i j : Bool) (u : R), coord S i j (q*u)=q*coord S i j u := by
    intro i j u
    cases i <;> cases j <;> simp [coord_apply]
    all_goals
      first
      | simpa using congrArg Prod.fst (h (u,0))
      | simpa using congrArg Prod.fst (h (0,u))
      | simpa using congrArg Prod.snd (h (u,0))
      | simpa using congrArg Prod.snd (h (0,u))
  refine ⟨(S (1,0)).1,(S (0,1)).1,(S (1,0)).2,(S (0,1)).2,?_⟩
  intro v
  have h11 := trace_scalar (coord S true true) (hcoord true true) v.1
  have h12 := trace_scalar (coord S true false) (hcoord true false) v.2
  have h21 := trace_scalar (coord S false true) (hcoord false true) v.1
  have h22 := trace_scalar (coord S false false) (hcoord false false) v.2
  simp [coord_apply] at h11 h12 h21 h22
  have hsum : S v=S (v.1,0)+S (0,v.2) := by
    have he : v=(v.1,0)+(0,v.2) := by apply Prod.ext <;> simp
    exact (congrArg S he).trans (map_add S _ _)
  rw [hsum]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,h11,h12,h21,h22] <;> ring

/-- Every possible reversing involution gives a solution to the impossible
norm equation. The only linearity assumption here is F₂-linearity. -/
lemma no_involutory_reverser (S : V ≃ₗ[F] V)
    (hrev : ∀ v : V, S (A v)=A.symm (S v))
    (hS : ∀ v : V, S (S v)=v) : False := by
  have hrev' (v : V) : S (A.symm v)=A (S v) := by
    have hh := hrev (A.symm v)
    have hh' := congrArg A hh
    simpa only [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply] using hh'.symm
  have ht (v : V) : S (q*v.1,q*v.2)=(q*(S v).1,q*(S v).2) := by
    rw [← A_trace v,map_add,hrev,hrev',add_comm (A.symm (S v)),A_trace]
  obtain ⟨a,b,c,d,hm⟩ := trace_matrix S.toLinearMap ht
  change ∀ v : V, S v=(a*v.1+b*v.2,c*v.1+d*v.2) at hm
  have hh1 := congrArg Prod.fst (hrev (1,0))
  simp only [A_apply,A_inv_apply,hm,Prod.fst,Prod.snd,mul_one,mul_zero,add_zero,zero_add] at hh1
  have hbc : r*(b+x*c)=q*a := by
    linear_combination hh1 + a*q_ps + (x*r*c-p*a)*two_R
  let beta := b+x*c+(x^2+1)*a
  have ha : a=r*beta := by
    dsimp [beta]
    linear_combination -hbc + a*bezout_r + ((1-q)*a)*two_R
  have hb0 : b+x*c=q*beta := by
    apply mul_left_cancel₀ r_ne
    calc
      r*(b+x*c)=q*a := hbc
      _ = r*(q*beta) := by rw [ha]; ring
  have hb : b=q*beta+x*c := by
    linear_combination hb0 - (x*c)*two_R
  have hs1 := congrArg Prod.fst (hS (1,0))
  simp only [hm,Prod.fst,Prod.snd,mul_one,mul_zero,add_zero,zero_add] at hs1
  let alpha := x*c+p*beta
  have hnorm : N alpha beta=x := by
    change (x*c+p*beta)^2+q*(x*c+p*beta)*beta+beta^2=x
    have hpa : p^2+q*p+1=x*r^2 := by
      linear_combination -det_A-p*q_ps+(p^2+p*s)*two_R
    have h1 : x*(a*a+b*c)=x := by rw [hs1,mul_one]
    have h2 : x*(r*beta*(r*beta)+(q*beta+x*c)*c)=x := by
      calc
        x*(r*beta*(r*beta)+(q*beta+x*c)*c) = x*(a*a+b*c) := by rw [← ha, ← hb]
        _ = x := h1
    linear_combination h2 + beta^2*hpa+(p*beta*x*c)*two_R
  exact norm_no_solution alpha beta hnorm

/-- Reversal and failure to be a product of any two F₂-linear involutions. -/
theorem concrete_counterexample :
    (∃ P : V ≃ₗ[F] V, ∀ v : V, P (A v)=A.symm (P v)) ∧
    ¬ ∃ B C : V ≃ₗ[F] V,
      (∀ v : V, B (B v)=v) ∧ (∀ v : V, C (C v)=v) ∧
      (∀ v : V, A v=B (C v)) := by
  refine ⟨⟨J,J_reverses⟩,?_⟩
  rintro ⟨B,C,hB,hC,hA⟩
  have hinv (v : V) : A.symm v=C (B v) := by
    apply A.injective
    rw [LinearEquiv.apply_symm_apply,hA,hC,hB]
  apply no_involutory_reverser B _ hB
  intro v
  rw [hA,hB,hinv,hB]

/-- The Laurent space is infinite-dimensional over the finite field. -/
lemma infinite_dimension : ¬ FiniteDimensional F V := by
  intro h
  letI : FiniteDimensional F V := h
  haveI : Finite V :=
    Finite.of_equiv (Fin (Module.finrank F V) → F)
      (Module.finBasis F V).equivFun.symm
  let f : ℕ → V := fun n => (T (n : ℤ),0)
  have hf : Function.Injective f := by
    intro m n hmn
    have hh := congrArg (fun v : V => v.1.coeff (m : ℤ)) hmn
    by_contra hne
    have hne' : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hne
    simpa [f,LaurentPolynomial.T_apply,hne',Ne.symm hne'] using hh
  haveI : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

/-- Negation of the forward implication 'reversible ⇒ product of two
involutions' on an actual infinite-dimensional vector space over F₂.
This is the original de Seguins Pazzis statement's counterexample;
all self-equivalences in the full linear group are quantified. -/
theorem original_conjecture_false :
    ¬ FiniteDimensional F V ∧
    ¬ (∀ U : V ≃ₗ[F] V,
      (∃ P : V ≃ₗ[F] V, ∀ v : V, P (U v)=U.symm (P v)) →
      ∃ B C : V ≃ₗ[F] V,
        (∀ v : V, B (B v)=v) ∧ (∀ v : V, C (C v)=v) ∧
        (∀ v : V, U v=B (C v))) := by
  refine ⟨infinite_dimension,?_⟩
  intro h
  exact concrete_counterexample.2 (h A concrete_counterexample.1)

/-- Exact negation of the original biconditional, rather than just a
restricted failure of the forward direction. -/
theorem original_biconditional_false :
    ¬ FiniteDimensional F V ∧
    ¬ (∀ U : V ≃ₗ[F] V,
      (∃ B C : V ≃ₗ[F] V,
        (∀ v : V, B (B v)=v) ∧ (∀ v : V, C (C v)=v) ∧
        (∀ v : V, U v=B (C v))) ↔
      (∃ P : V ≃ₗ[F] V, ∀ v : V, P (U v)=U.symm (P v))) := by
  refine ⟨infinite_dimension,?_⟩
  intro h
  exact concrete_counterexample.2 ((h A).mpr concrete_counterexample.1)

end F2Reversibility

#print axioms F2Reversibility.trace_scalar
#print axioms F2Reversibility.norm_no_solution
#print axioms F2Reversibility.concrete_counterexample
#print axioms F2Reversibility.original_conjecture_false

#print axioms F2Reversibility.original_biconditional_false

end
