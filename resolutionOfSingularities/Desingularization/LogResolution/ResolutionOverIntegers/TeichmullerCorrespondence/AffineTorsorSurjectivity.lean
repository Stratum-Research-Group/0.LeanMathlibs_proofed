import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsorEvalCoords
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

namespace JouanolouTrick
section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] {M : ℕ}

noncomputable def mvPolynomialEquivAdjoin (A : Subalgebra Λ K) (w : Fin M → K₁) (hw : AlgebraicIndependent K w) :
    MvPolynomial (Fin M) A ≃+* adjoinCoords A w :=
  RingEquiv.ofBijective ((evalCoords A w).codRestrict (adjoinCoords A w) (evalCoords_mem_adjoinCoords A w))
    ⟨fun p q h => evalCoords_injective A w hw (congrArg Subtype.val h), fun b => by
      obtain ⟨q, hq⟩ := exists_evalCoords_eq A w b.2; exact ⟨q, Subtype.ext hq⟩⟩

noncomputable def evalCoordsZero (A : Subalgebra Λ K) (w : Fin M → K₁) (hw : AlgebraicIndependent K w) :
    adjoinCoords A w →+* A :=
  (constantCoeff : MvPolynomial (Fin M) A →+* A).comp (mvPolynomialEquivAdjoin A w hw).symm.toRingHom

theorem evalCoordsZero_algebraMap (A : Subalgebra Λ K) (w : Fin M → K₁) (hw : AlgebraicIndependent K w) (a : K) (ha : a ∈ A)
    (h : algebraMap K K₁ a ∈ adjoinCoords A w) : evalCoordsZero A w hw ⟨algebraMap K K₁ a, h⟩ = ⟨a, ha⟩ := by
  have he : (mvPolynomialEquivAdjoin A w hw) (C ⟨a, ha⟩) = ⟨algebraMap K K₁ a, h⟩ := Subtype.ext (evalCoords_C A w _)
  simp only [evalCoordsZero, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [← he, RingEquiv.symm_apply_apply, constantCoeff_C]

variable [FaithfulSMul Λ K] [FaithfulSMul Λ K₁]

theorem exists_dominates_of_mem_spec (hB : ChartAxioms Λ) (A : Subalgebra Λ K) (w : Fin M → K₁) (hw : AlgebraicIndependent K w)
    {R : Subalgebra Λ K} (hR : R ∈ spec A) : ∃ R₁ ∈ spec (adjoinCoords A w), Dominates (comapBase R₁) R := by
  have hAR : A ≤ R := CubeExtension.le_of_mem_spec hR
  obtain ⟨p, hp, hpiff, hRl, _⟩ := hB.atPrime hAR hR
  let θ := evalCoordsZero A w hw
  let P : Ideal (adjoinCoords A w) := Ideal.comap θ p
  have hP : P.IsPrime := Ideal.comap_isPrime θ p
  let R₁ := localizationAt (adjoinCoords A w) P
  have hup : ∀ a ∈ A, algebraMap K K₁ a ∈ adjoinCoords A w := fun a ha =>
    Algebra.subset_adjoin (Or.inl (mem_mapToExtensionField.2 ⟨a, ha, rfl⟩))
  have hmemP : ∀ a (ha : a ∈ A), ((⟨algebraMap K K₁ a, hup a ha⟩ : adjoinCoords A w) ∈ P ↔ (⟨a, ha⟩ : A) ∈ p) := by
    intro a ha
    show θ _ ∈ p ↔ _
    rw [evalCoordsZero_algebraMap A w hw a ha]
  have hle : ∀ a ∈ A, algebraMap K K₁ a ∈ R₁ := fun a ha => le_localizationAt _ P (hup a ha)
  have hRR₁ : R ≤ comapBase R₁ := by
    rw [hRl]
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hle x hx
    · show algebraMap K K₁ (b : K)⁻¹ ∈ R₁
      rw [map_inv₀]
      have hb' : (⟨algebraMap K K₁ b, hup b b.2⟩ : adjoinCoords A w) ∉ P := fun h => hb ((hmemP b b.2).1 h)
      exact Algebra.subset_adjoin (Or.inr ⟨_, hb', rfl⟩)
  have hnotU : ∀ a (ha : a ∈ A), (⟨a, ha⟩ : A) ∈ p → ¬ IsUnitIn R₁ (algebraMap K K₁ a) := by
    intro a ha hap ⟨_, ha0, hinv⟩
    obtain ⟨c, d, hd, hcd⟩ := (NormalizedBlowupLocalization.mem_localizationAt_iff hP).1 hinv
    have hd0 : (d : K₁) ≠ 0 := NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hd
    apply hd
    have hdc : d = c * ⟨algebraMap K K₁ a, hup a ha⟩ := by
      apply Subtype.ext
      show (d : K₁) = c * algebraMap K K₁ a
      field_simp at hcd
      rw [hcd, mul_comm]
    rw [hdc]
    exact P.mul_mem_left c ((hmemP a ha).2 hap)
  refine ⟨R₁, ⟨P, hP, rfl⟩, hRR₁, ?_⟩
  rintro x ⟨hxR, hxU⟩
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.1 hR).2.2 _ hxR
  have hap : (⟨a, ha⟩ : A) ∈ p := by
    rw [hpiff]
    rintro ⟨_, ha0, hainv⟩
    apply hxU
    refine ⟨hxR, div_ne_zero ha0 hbU.2.1, ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact R.mul_mem (hAR hb) hainv
  refine ⟨hRR₁ hxR, fun hU => hnotU a ha hap ?_⟩
  obtain ⟨hx1, hx0, hxinv⟩ := hU
  have hb1 : algebraMap K K₁ b⁻¹ ∈ R₁ := hRR₁ hbU.2.2
  refine ⟨hle a ha, (map_ne_zero _).2 (fun h => hx0 (by simp [h])), ?_⟩
  have hb0 : b ≠ 0 := hbU.2.1
  have : (algebraMap K K₁ a)⁻¹ = algebraMap K K₁ (a / b)⁻¹ * algebraMap K K₁ b⁻¹ := by
    rw [← map_mul, ← map_inv₀]; congr 1; field_simp
  rw [this]
  exact R₁.mul_mem hxinv hb1
end
end JouanolouTrick

theorem affineTorsorSurjective_of_chartAxioms (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (hB : ChartAxioms Λ) : AffineTorsorSurjective Λ := by
  intro K _ _ _ jj F Q K₁ _ _ _ _ _ z hz _
  refine ⟨fun R₁ hR₁ => ?_, fun R hR => ?_⟩
  · obtain ⟨a, A, hAc, hAeq, hR₁A⟩ := hR₁
    have hAR₁ : ∀ x ∈ A, algebraMap K K₁ x ∈ R₁ := fun x hx =>
      CubeExtension.le_of_mem_spec hR₁A (Algebra.subset_adjoin (Or.inl (JouanolouTrick.mem_mapToExtensionField.2 ⟨x, hx, rfl⟩)))
    obtain ⟨R, ⟨hRA, hd⟩, _⟩ := hB.centre (JouanolouTrick.isLocalSubalgebra_comapBase (hB.spec_iff.1 hR₁A).1) (JouanolouTrick.le_comapBase_iff.2 hAR₁)
    rw [hAeq] at hRA
    exact ⟨R, hRA.1, hd⟩
  · obtain ⟨a, ha⟩ := Q.cover R hR
    obtain ⟨A, hAc, _, hAeq⟩ := Q.aff a
    have hRA : R ∈ spec A := by rw [hAeq]; exact ⟨hR, ha⟩
    have hw := affineTorsorCoordsAlgebraicIndependent Λ K K₁ Q.M Q.s z Q.ne hz a
    obtain ⟨R₁, hR₁, hd⟩ := JouanolouTrick.exists_dominates_of_mem_spec hB A (affineTorsorFiberCoords Q.s z a) hw hRA
    exact ⟨R₁, ⟨a, A, hAc, hAeq, hR₁⟩, hd⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
