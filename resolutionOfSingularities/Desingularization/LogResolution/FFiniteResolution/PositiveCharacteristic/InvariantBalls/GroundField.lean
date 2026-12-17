import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.OverPrimeSubfield
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFiniteEquivalences
open scoped NNReal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]
theorem groundField_frobenius_finite [Desingularization.LogResolution.FFiniteCharPos k] : ∃ _ : ExpChar (groundField k Ω) (ringExpChar Ω), (frobenius (groundField k Ω) (ringExpChar Ω)).Finite := by
  rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k Ω]
  obtain ⟨hp, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨hp⟩
  let e : k ≃+* groundField k Ω := (algebraMap k Ω).rangeRestrictFieldEquiv
  haveI : CharP (groundField k Ω) (ringExpChar k) := charP_of_injective_ringHom (f := e.toRingHom) e.injective _
  refine ⟨inferInstance, ?_⟩
  have h : (frobenius k (ringExpChar k)).Finite := (Desingularization.LogResolution.FFiniteRings.FFiniteFrobeniusFinite.fFiniteCharPos_iff_isFFinite k (ringExpChar k)).1 inferInstance
  have e2 : frobenius (groundField k Ω) (ringExpChar k) = e.toRingHom.comp ((frobenius k (ringExpChar k)).comp e.symm.toRingHom) :=
    RingHom.ext fun x => by simp [frobenius_def]
  rw [e2]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp (h.comp (RingHom.Finite.of_surjective _ e.symm.surjective))

theorem normValuation_eq_one_of_mem_groundField {η : SeminormPoint k K} {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) : ∀ c ∈ groundField k Ω, c ≠ 0 → normValuation Ω c = 1 := by
  have hle : ∀ x : k, ‖algebraMap k Ω x‖ ≤ 1 := fun x => by rw [← P.commutes, hP.2]; exact η.triv x
  rintro _ ⟨x, rfl⟩ h0
  refine NNReal.eq (le_antisymm (hle x) ?_)
  have := hle x⁻¹
  rw [map_inv₀, norm_inv] at this
  exact (inv_le_one₀ (norm_pos_iff.2 h0)).1 this

theorem isAffineModel_imageSubalgebra [Desingularization.LogResolution.FFiniteCharPos k] {η : SeminormPoint k K} {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) {L : IntermediateField (PrimeField Ω) Ω}
    (hL : IsImageOf P L) {A : Subalgebra k K} (hA : A.FG) (hle : ∀ f ∈ A, η.v f ≤ 1) (hfr : IsFractionSubalgebra A) :
    IsAffineModel (groundField k Ω) (normValuation Ω) L (imageSubalgebra P A) := by
  classical
  refine ⟨⟨?_, groundField_frobenius_finite, ?_⟩, ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, A.algebraMap_mem x, P.commutes x⟩
  · obtain ⟨s, rfl⟩ := hA
    refine ⟨s.image P, le_antisymm ?_ (Algebra.adjoin_le ?_)⟩
    · rintro _ ⟨x, hx, rfl⟩
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem P hx)))
      | algebraMap c => exact Algebra.subset_adjoin (Or.inl ⟨c, (P.commutes c).symm⟩)
      | add x y _ _ hx hy => rw [RingHom.map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [RingHom.map_mul]; exact mul_mem hx hy
    · rintro z (⟨x, rfl⟩ | hz)
      · exact ⟨_, Subalgebra.algebraMap_mem _ x, P.commutes x⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact ⟨x, Algebra.subset_adjoin hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact NNReal.coe_le_one.1 ((hP.2 x).trans_le (hle x hx))
  · obtain ⟨x, rfl⟩ := (hL f).1 hf
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
    exact ⟨P a, ⟨a, ha, rfl⟩, P b, ⟨b, hb, rfl⟩, map_div₀ P a b⟩
  · rintro ⟨_, ⟨a, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩
    exact (hL _).2 ⟨a / b, map_div₀ P a b⟩
end

theorem setupImageIsAffineOverGround_of_setupProperties (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (h2 : EssFiniteTypeOfIntermediateField k) (h8 : SetupProperties k) : SetupImageIsAffineOverGround k := by
  classical
  intro K _ _ Ω _ _ _ j K₀ χ η A R₀ Ps P hS hP
  obtain ⟨hK, -, -, -, hle, -⟩ := h8 K₀ χ η A R₀ Ps hS
  have hL : IsImageOf P (adjoinTuple (overPrimeSubfield (K₀.map P)) fun i => P (χ i)) := by
    intro z
    rw [adjoinTuple_overPrimeSubfield, mem_overPrimeSubfield]
    constructor
    · intro hz
      have : adjoinTuple (K₀.map P) (fun i => P (χ i)) ≤ P.fieldRange := by
        refine sup_le ?_ (IntermediateField.adjoin_le_iff.2 ?_)
        · rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
        · rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩
      exact this hz
    · rintro ⟨f, rfl⟩
      have : IntermediateField.adjoin k (Set.range K₀.val ∪ Set.range χ) ≤
          (adjoinTuple (K₀.map P) fun i => P (χ i)).comap P := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ (⟨x, rfl⟩ | ⟨i, rfl⟩)
        · exact (le_sup_left : K₀.map P ≤ _) ⟨x, x.2, rfl⟩
        · exact (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      rw [hS.vars.2] at this
      exact this trivial
  refine ⟨hL, ⟨?_, normValuation_eq_one_of_mem_groundField hP, groundField_frobenius_finite, ?_⟩, ?_, isAffineModel_imageSubalgebra hP hL hS.fg hle hS.frac⟩
  · rintro _ ⟨x, rfl⟩
    exact (K₀.map P).algebraMap_mem x
  · obtain ⟨s, hs⟩ := IntermediateField.fg_top_iff.2 (h2 hK K₀)
    refine ⟨s.image fun x : K₀ => P x, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : (⟨x, hx⟩ : K₀) ∈ IntermediateField.adjoin k (s : Set K₀) := by rw [hs]; trivial
    have key : ∀ y ∈ IntermediateField.adjoin k (s : Set K₀),
        P y ∈ Subfield.closure ((groundField k Ω : Set Ω) ∪ ↑(s.image fun x : K₀ => P x)) := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem y hy => exact Subfield.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy)))
      | algebraMap c => exact Subfield.subset_closure (Or.inl ⟨c, (P.commutes c).symm⟩)
      | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul]; exact mul_mem hx hy
      | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀]; exact inv_mem hx
    exact key _ hx'
  · let f : K₀.val.fieldRange →+* overPrimeSubfield (K₀.map P) :=
      ((P : K →+* Ω).comp K₀.val.fieldRange.val.toRingHom).codRestrict (overPrimeSubfield (K₀.map P)).toSubfield fun x => by
        obtain ⟨_, y, rfl⟩ := x
        exact ⟨y, y.2, rfl⟩
    have hf : Function.Surjective f := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, ⟨x, hx⟩, rfl⟩, rfl⟩
    exact AlgebraicIndependent.ringHom_of_comp_eq f (P : K →+* Ω) hS.vars.1 hf P.injective rfl
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionTransfer
