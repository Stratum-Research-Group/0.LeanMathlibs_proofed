import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DehomogenizedResidue
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace ExistsClosedEmbeddingIntoAmbient
open MvPolynomial

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {N : ℕ} {K : Type u} [Field K] [Algebra Λ K]
  (s : Fin (N + 1) → K)

theorem residue_zero : residue (Λ := Λ) (N := N) s 0 = 0 := by simpa using residue_algebraMap (Λ := Λ) (N := N) s (0 : Λ)

theorem residue_sub {x y : PolynomialFractionField Λ N} (hx : x ∈ localizationAtKernel s) (hy : y ∈ localizationAtKernel s) : residue s (x - y) = residue s x - residue s y := by
  have h := residue_add s (Subalgebra.sub_mem _ hx hy) hy
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem residue_ne_zero_iff {x : PolynomialFractionField Λ N} (hx : x ∈ localizationAtKernel s) : residue s x ≠ 0 ↔ IsUnitIn (localizationAtKernel s) x := by
  constructor
  · intro h
    obtain ⟨a, b, hb, rfl⟩ := hx
    rw [residue_eq_div s hb rfl] at h
    have ha : evalDehomogenized s a ≠ 0 := by intro h0; apply h; rw [h0, zero_div]
    refine ⟨⟨a, b, hb, rfl⟩, div_ne_zero (algebraMap_ne_zero_of_evalDehomogenized_ne_zero s ha) (algebraMap_ne_zero_of_evalDehomogenized_ne_zero s hb), ⟨b, a, ha, by rw [inv_div]⟩⟩
  · rintro ⟨-, h0, hinv⟩ h
    have := residue_mul s hx hinv
    rw [mul_inv_cancel₀ h0, residue_one, h, zero_mul] at this
    exact one_ne_zero this

theorem residue_inv {x : PolynomialFractionField Λ N} (hx : x ∈ localizationAtKernel s) (h : residue s x ≠ 0) : x⁻¹ ∈ localizationAtKernel s ∧ residue s x⁻¹ = (residue s x)⁻¹ := by
  have hU := (residue_ne_zero_iff s hx).1 h
  refine ⟨hU.2.2, ?_⟩
  have := residue_mul s hx hU.2.2
  rw [mul_inv_cancel₀ hU.2.1, residue_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem residue_div {x y : PolynomialFractionField Λ N} (hx : x ∈ localizationAtKernel s) (hy : y ∈ localizationAtKernel s) (h : residue s y ≠ 0) :
    x / y ∈ localizationAtKernel s ∧ residue s (x / y) = residue s x / residue s y := by
  obtain ⟨hi, hr⟩ := residue_inv s hy h
  refine ⟨Subalgebra.mul_mem _ hx hi, ?_⟩
  rw [div_eq_mul_inv, residue_mul s hx hi, hr, div_eq_mul_inv]

theorem residue_pow {x : PolynomialFractionField Λ N} (hx : x ∈ localizationAtKernel s) (n : ℕ) : residue s (x ^ n) = residue s x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih => rw [pow_succ, residue_mul s (Subalgebra.pow_mem _ hx _) hx, ih, pow_succ]

variable {s}

theorem div_mem_localizationAtKernel_and_residue_eq (hs : ∀ a, s a ≠ 0) (i c : Fin (N + 1)) : homogeneousCoordinates Λ N i / homogeneousCoordinates Λ N c ∈ localizationAtKernel s ∧
    residue s (homogeneousCoordinates Λ N i / homogeneousCoordinates Λ N c) = s i / s c := by
  have hc : evalDehomogenized s (homogeneousCoordinatePolynomials Λ N c) ≠ 0 := by rw [evalDehomogenized_homogeneousCoordinatePolynomials s hs]; exact div_ne_zero (hs c) (hs 0)
  refine ⟨⟨homogeneousCoordinatePolynomials Λ N i, homogeneousCoordinatePolynomials Λ N c, hc, by rw [homogeneousCoordinates_eq, homogeneousCoordinates_eq]⟩, ?_⟩
  rw [residue_eq_div s hc (by rw [homogeneousCoordinates_eq, homogeneousCoordinates_eq]), evalDehomogenized_homogeneousCoordinatePolynomials s hs, evalDehomogenized_homogeneousCoordinatePolynomials s hs]
  field_simp [hs 0, hs c]

variable [FaithfulSMul Λ K]

def MapsOntoByResidue (A : Subalgebra Λ (PolynomialFractionField Λ N)) (B : Subalgebra Λ K) : Prop :=
  A ≤ localizationAtKernel s ∧ (∀ x ∈ A, residue s x ∈ B) ∧ ∀ z ∈ B, ∃ x ∈ A, residue s x = z

theorem mapsOntoByResidue_projectiveChart (hs : ∀ a, s a ≠ 0) (c : Fin (N + 1)) :
    MapsOntoByResidue (s := s) (projectiveChart (k := Λ) (homogeneousCoordinates Λ N) c) (projectiveChart (k := Λ) s c) := by
  have hle : projectiveChart (k := Λ) (homogeneousCoordinates Λ N) c ≤ localizationAtKernel s :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (div_mem_localizationAtKernel_and_residue_eq hs i c).1)
  refine ⟨hle, fun x hx => ?_, fun z hz => ?_⟩
  · induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [(div_mem_localizationAtKernel_and_residue_eq hs i c).2]; exact div_mem_projectiveChart s c i
    | algebraMap r => rw [residue_algebraMap]; exact Subalgebra.algebraMap_mem _ r
    | add x y hx' hy' hx hy => rw [residue_add s (hle hx') (hle hy')]; exact Subalgebra.add_mem _ hx hy
    | mul x y hx' hy' hx hy => rw [residue_mul s (hle hx') (hle hy')]; exact Subalgebra.mul_mem _ hx hy
  · induction hz using Algebra.adjoin_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact ⟨_, div_mem_projectiveChart _ c i, (div_mem_localizationAtKernel_and_residue_eq hs i c).2⟩
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, residue_algebraMap s r⟩
    | add z w _ _ hz hw =>
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨y, hy, rfl⟩ := hw
      exact ⟨x + y, Subalgebra.add_mem _ hx hy, residue_add s (hle hx) (hle hy)⟩
    | mul z w _ _ hz hw =>
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨y, hy, rfl⟩ := hw
      exact ⟨x * y, Subalgebra.mul_mem _ hx hy, residue_mul s (hle hx) (hle hy)⟩

theorem mapsOntoByResidue_away (hB : ChartAxioms Λ) {A : Subalgebra Λ (PolynomialFractionField Λ N)} {B : Subalgebra Λ K} (h : MapsOntoByResidue (s := s) A B)
    {f : PolynomialFractionField Λ N} (hf : f ∈ A) (hf0 : residue s f ≠ 0) : MapsOntoByResidue (s := s) (away A f) (away B (residue s f)) := by
  obtain ⟨hle, h1, h2⟩ := h
  have hfη := hle hf
  have hf0' : f ≠ 0 := by rintro rfl; exact hf0 (residue_zero s)
  obtain ⟨hfi, hfr⟩ := residue_inv s hfη hf0
  have hfB := h1 f hf
  have hA : ∀ x ∈ away A f, ∃ n : ℕ, f ^ n * x ∈ A := fun x hx => (hB.mem_away hf hf0').1 hx
  have hxη : ∀ x ∈ away A f, x ∈ localizationAtKernel s := by
    intro x hx
    obtain ⟨n, hn⟩ := hA x hx
    have : x = f ^ n * x * f⁻¹ ^ n := by
      rw [mul_comm (f ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ hf0', one_pow, mul_one]
    rw [this]; exact Subalgebra.mul_mem _ (hle hn) (Subalgebra.pow_mem _ hfi _)
  refine ⟨hxη, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨n, hn⟩ := hA x hx
    refine (hB.mem_away hfB hf0).2 ⟨n, ?_⟩
    have := h1 _ hn
    rwa [residue_mul s (Subalgebra.pow_mem _ hfη _) (hxη x hx), residue_pow s hfη] at this
  · obtain ⟨n, hn⟩ := (hB.mem_away hfB hf0).1 hz
    obtain ⟨x0, hx0, hx0e⟩ := h2 _ hn
    have hfA : f⁻¹ ∈ away A f := Algebra.subset_adjoin (Or.inr rfl)
    have hAle : A ≤ away A f := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    refine ⟨x0 * f⁻¹ ^ n, Subalgebra.mul_mem _ (hAle hx0) (Subalgebra.pow_mem _ hfA _), ?_⟩
    rw [residue_mul s (hle hx0) (Subalgebra.pow_mem _ hfi _), residue_pow s hfi, hfr, hx0e]
    rw [mul_comm (residue s f ^ n) z, mul_assoc, ← mul_pow, mul_inv_cancel₀ hf0, one_pow, mul_one]

end ExistsClosedEmbeddingIntoAmbient
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
