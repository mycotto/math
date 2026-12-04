import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-! The index-three hexagonal sublattice parametrization in §3 of
    Hexagonal Optimality of Both Gaussian Gabor Frame Bounds at Every Density. -/

set_option autoImplicit false

namespace GaborIndexThree

/-- The hexagonal quadratic form, with integer-valued coordinates. -/
def K (m n : ℤ) : ℤ := m ^ 2 + m * n + n ^ 2

/-- The actual congruence subtype of the integer lattice. -/
def Lattice : Type := {p : ℤ × ℤ // p.1 ≡ p.2 [ZMOD 3]}

/-- The parametrization lands in the specified congruence class. -/
theorem map_modEq (r s : ℤ) : r - s ≡ r + 2 * s [ZMOD 3] := by
  change (r - s) % 3 = (r + 2 * s) % 3
  omega

/-- The forward map into the congruence subtype. -/
def forward (p : ℤ × ℤ) : Lattice :=
  ⟨(p.1 - p.2, p.1 + 2 * p.2), map_modEq p.1 p.2⟩

/-- Coordinate formula for the forward map. -/
theorem forward_coords (r s : ℤ) :
    (forward (r, s)).val = (r - s, r + 2 * s) := rfl

/-- Both inverse numerators are exactly divisible by three.
    The equations explicitly certify exactness of integer division. -/
theorem inverse_exact (m n : ℤ) (h : m ≡ n [ZMOD 3]) :
    3 * ((2 * m + n) / 3) = 2 * m + n ∧
    3 * ((n - m) / 3) = n - m := by
  change m % 3 = n % 3 at h
  have ha : 2 * m + n = 3 * (2 * (m / 3) + n / 3 + m % 3) := by
    omega
  have hb : n - m = 3 * (n / 3 - m / 3) := by
    omega
  constructor
  · rw [ha]
    omega
  · rw [hb]
    omega

/-- The explicit integer inverse; no choice of preimage is needed. -/
def inverse (q : Lattice) : ℤ × ℤ :=
  ((2 * q.val.1 + q.val.2) / 3, (q.val.2 - q.val.1) / 3)

/-- The inverse applied after the forward map is the identity on ℤ². -/
theorem inverse_forward (p : ℤ × ℤ) : inverse (forward p) = p := by
  rcases p with ⟨r, s⟩
  apply Prod.ext
  · change (2 * (r - s) + (r + 2 * s)) / 3 = r
    omega
  · change ((r + 2 * s) - (r - s)) / 3 = s
    omega

/-- The forward map applied after the inverse is the identity on the
    congruence subtype, including its proof component by subtype extensionality. -/
theorem forward_inverse (q : Lattice) : forward (inverse q) = q := by
  rcases q with ⟨⟨m, n⟩, h⟩
  rcases inverse_exact m n h with ⟨h₁, h₂⟩
  apply Subtype.ext
  apply Prod.ext
  · change (2 * m + n) / 3 - (n - m) / 3 = m
    omega
  · change (2 * m + n) / 3 + 2 * ((n - m) / 3) = n
    omega

/-- The explicit equivalence, with both inverse laws supplied. -/
def latticeEquiv : (ℤ × ℤ) ≃ Lattice where
  toFun := forward
  invFun := inverse
  left_inv := inverse_forward
  right_inv := forward_inverse

/-- The specified parametrization is genuinely bijective. -/
theorem forward_bijective : Function.Bijective forward := by
  exact latticeEquiv.bijective

/-- Exact scaling of the quadratic form, for all integer r and s. -/
theorem K_scale (r s : ℤ) :
    K (r - s) (r + 2 * s) = 3 * K r s := by
  unfold K
  ring

/-- Scaling expressed directly using the equivalence into the subtype. -/
theorem latticeEquiv_K (p : ℤ × ℤ) :
    K (latticeEquiv p).val.1 (latticeEquiv p).val.2 = 3 * K p.1 p.2 := by
  exact K_scale p.1 p.2

end GaborIndexThree


#print axioms GaborIndexThree.map_modEq
#print axioms GaborIndexThree.forward
#print axioms GaborIndexThree.forward_coords
#print axioms GaborIndexThree.inverse_exact
#print axioms GaborIndexThree.inverse
#print axioms GaborIndexThree.inverse_forward
#print axioms GaborIndexThree.forward_inverse
#print axioms GaborIndexThree.latticeEquiv
#print axioms GaborIndexThree.forward_bijective
#print axioms GaborIndexThree.K_scale
#print axioms GaborIndexThree.latticeEquiv_K
