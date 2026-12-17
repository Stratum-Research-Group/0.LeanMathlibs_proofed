import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.GeneratedSubring
section
section
open IsLocalRing
universe u

section
variable {A : Type u} [CommRing A] [IsLocalRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.sum_residue_smul_toCotangent {s : ℕ} (x : Fin s → A) (h : ∀ l, x l ∈ maximalIdeal A) (c : Fin s → A) :
    ∑ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
      (maximalIdeal A).toCotangent ⟨∑ l, c l * x l, Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l)⟩ := by
  have e1 : ∀ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
      (maximalIdeal A).toCotangent (c l • ⟨x l, h l⟩) := fun l => by
    rw [map_smul]
    exact algebraMap_smul (ResidueField A) (c l) _
  simp only [e1, ← map_sum]
  congr 1
  ext
  simp [smul_eq_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPartOfRegularSystemOfParameters_iff {s : ℕ} (x : Fin s → A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x ↔ (∀ l, x l ∈ maximalIdeal A) ∧
    ∀ c : Fin s → A, ∑ l, c l * x l ∈ maximalIdeal A ^ 2 → ∀ l, c l ∈ maximalIdeal A := by
  constructor
  · rintro ⟨h, hli⟩
    refine ⟨h, fun c hc l => ?_⟩
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun l => residue A (c l))
      (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.sum_residue_smul_toCotangent x h c, Ideal.toCotangent_eq_zero]; exact hc) l
    exact (residue_eq_zero_iff _).1 this
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    choose c hcg using fun l => residue_surjective (R := A) (g l)
    have hg' : g = fun l => residue A (c l) := funext fun l => (hcg l).symm
    subst hg'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.sum_residue_smul_toCotangent x h c, Ideal.toCotangent_eq_zero] at hg
    exact (residue_eq_zero_iff _).2 (hc c hg l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPartOfRegularSystemOfParameters_map_ringEquiv {A' : Type u} [CommRing A'] [IsLocalRing A'] (e : A ≃+* A') {s : ℕ} {x : Fin s → A}
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun l => e (x l)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPartOfRegularSystemOfParameters_iff] at hx ⊢
  obtain ⟨h, hc⟩ := hx
  have hm : ∀ y : A, e y ∈ maximalIdeal A' ↔ y ∈ maximalIdeal A := fun y => by
    rw [← map_ringEquiv_maximalIdeal e, Ideal.mem_map_of_equiv]
    exact ⟨fun ⟨z, hz, hze⟩ => e.injective hze ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  have hm2 : ∀ y : A, e y ∈ maximalIdeal A' ^ 2 ↔ y ∈ maximalIdeal A ^ 2 := fun y => by
    rw [← map_ringEquiv_maximalIdeal e, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
    exact ⟨fun ⟨z, hz, hze⟩ => e.injective hze ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
  refine ⟨fun l => (hm _).2 (h l), fun c' hc' l => ?_⟩
  have key : e (∑ l, e.symm (c' l) * x l) = ∑ l, c' l * e (x l) := by simp [map_sum]
  have := hc (fun l => e.symm (c' l)) ((hm2 _).1 (key ▸ hc')) l
  simpa using (hm _).2 this
end

section
variable {R S' B : Type u} [CommRing R] [CommRing S'] [CommRing B] (φ : R →+* B) (ψ : S' →+* B)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.left_mem_generatedSubring (x : R) : φ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := Subring.subset_closure (Or.inl ⟨x, rfl⟩)
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring (y : S') : ψ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := Subring.subset_closure (Or.inr ⟨y, rfl⟩)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.leftToGeneratedSubring : R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := φ.codRestrict _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.left_mem_generatedSubring φ ψ)
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.rightToGeneratedSubring : S' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ := ψ.codRestrict _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ)

variable [IsLocalRing B]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) := (maximalIdeal B).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ).subtype

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPrime_maximalIdealComap : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ).IsPrime := Ideal.comap_isPrime _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_maximalIdealComap (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ ↔ (b : B) ∈ maximalIdeal B := Iff.rfl

variable {a : S'} {z : Ideal S'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isLocalization_maximalIdealComap (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z ψ) : IsLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ).primeCompl B := by
  rw [isLocalization_iff]
  refine ⟨fun y => ?_, fun b => ?_, fun {x y} h => ⟨1, by simpa using Subtype.ext h⟩⟩
  · have : (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ := y.2
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_maximalIdealComap] at this
    exact (IsLocalRing.notMem_maximalIdeal.1 this)
  · obtain ⟨y, m, hm, e⟩ := hBz.2.1 b
    have hm' : (⟨ψ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ m⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ).primeCompl := by
      show ¬ (_ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.mem_maximalIdealComap]
      exact fun h => hm ((hBz.2.2.2.1 m).1 h)
    refine ⟨(⟨ψ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ y⟩, ⟨_, hm'⟩), ?_⟩
    show b * ψ m = ψ y
    rw [mul_comm, e]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizationGeneratedSubringEquiv (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z ψ) : Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ) ≃ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ] B :=
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isLocalization_maximalIdealComap φ ψ hBz
  IsLocalization.algEquiv (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ).primeCompl (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ)) B

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizationGeneratedSubringEquiv_algebraMap (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z ψ) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizationGeneratedSubringEquiv φ ψ hBz (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ)) b) = (b : B) := by
  rw [AlgEquiv.commutes]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isFractionRing_generatedSubring [IsDomain B] {LL : Type u} [Field LL] [Algebra B LL] [IsFractionRing B LL] (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z ψ) :
    IsFractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) LL := by
  rw [IsFractionRing, isLocalization_iff]
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) LL) := fun x y h =>
    Subtype.ext (IsFractionRing.injective B LL h)
  refine ⟨fun y => ?_, fun l => ?_, fun {x y} h => ⟨1, by rw [hinj h]⟩⟩
  · apply IsUnit.mk0
    intro h0
    have : (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) = 0 := hinj (by rw [h0, map_zero])
    exact nonZeroDivisors.coe_ne_zero y this
  · obtain ⟨⟨b₁, b₂⟩, hl⟩ := IsLocalization.surj (nonZeroDivisors B) l
    obtain ⟨y₁, m₁, hm₁, e₁⟩ := hBz.2.1 b₁
    obtain ⟨y₂, m₂, hm₂, e₂⟩ := hBz.2.1 (b₂ : B)
    have u₁ := hBz.2.2.1 m₁ hm₁
    have u₂ := hBz.2.2.1 m₂ hm₂
    have hb₂ : (b₂ : B) ≠ 0 := nonZeroDivisors.coe_ne_zero b₂
    have hd : ψ y₂ * ψ m₁ ≠ 0 := by
      rw [← e₂]
      exact mul_ne_zero (mul_ne_zero u₂.ne_zero hb₂) u₁.ne_zero
    refine ⟨(⟨ψ y₁ * ψ m₂, Subring.mul_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ _)⟩,
      ⟨⟨ψ y₂ * ψ m₁, Subring.mul_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ _)⟩,
        mem_nonZeroDivisors_of_ne_zero (fun h => hd (congrArg Subtype.val h))⟩), ?_⟩
    show l * algebraMap B LL (ψ y₂ * ψ m₁) = algebraMap B LL (ψ y₁ * ψ m₂)
    simp only at hl
    rw [← e₁, ← e₂]
    calc l * algebraMap B LL (ψ m₂ * ↑b₂ * ψ m₁)
          = (l * algebraMap B LL ↑b₂) * algebraMap B LL (ψ m₂ * ψ m₁) := by
          rw [map_mul, map_mul, map_mul]; ring
      _ = algebraMap B LL (ψ m₁ * b₁ * ψ m₂) := by rw [hl]; simp only [map_mul]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.finiteType_generatedSubring (hfg : ∃ G : Finset S', ∀ y : S', ψ y ∈ Subring.closure (Set.range φ ∪ ψ '' G)) :
    letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.leftToGeneratedSubring φ ψ).toAlgebra; Algebra.FiniteType R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) := by
  letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.leftToGeneratedSubring φ ψ).toAlgebra
  classical
  obtain ⟨G, hG⟩ := hfg
  refine ⟨⟨G.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.rightToGeneratedSubring φ ψ), ?_⟩⟩
  rw [eq_top_iff]
  rintro b -
  let S₁ : Subring B :=
    (Algebra.adjoin R ((G.image (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.rightToGeneratedSubring φ ψ) : Finset _) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ))).toSubring.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ).subtype
  have h1 : Set.range φ ∪ ψ '' G ⊆ S₁ := by
    rintro _ (⟨x, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.leftToGeneratedSubring φ ψ x, Subalgebra.algebraMap_mem _ x, rfl⟩
    · refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.rightToGeneratedSubring φ ψ g, Algebra.subset_adjoin ?_, rfl⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨g, hg, rfl⟩
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ ≤ S₁ := by
    apply Subring.closure_le.2
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact h1 (Or.inl ⟨x, rfl⟩)
    · exact (Subring.closure_le.2 h1) (hG y)
  obtain ⟨b', hb', hbb⟩ := h2 b.2
  have : b' = b := Subtype.ext hbb
  rw [← this]
  exact hb'

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.GeneratedSubring
