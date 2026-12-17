import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace SubalgebraMapComap

theorem map_val_comap_val_of_le {L : IntermediateField k Ω} {B : Subalgebra k Ω} (h : B ≤ L.toSubalgebra) :
    (B.comap L.val).map L.val = B := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, h hx⟩, hx, rfl⟩⟩

theorem map_sup_of_algHom {L : IntermediateField k Ω} (f : L →ₐ[k] Ω) (S T : Subalgebra k L) :
    (S ⊔ T).map f = S.map f ⊔ T.map f := (Subalgebra.gc_map_comap f).l_sup

theorem comap_val_sup_of_le {L : IntermediateField k Ω} {B T : Subalgebra k Ω} (hB : B ≤ L.toSubalgebra)
    (hT : T ≤ L.toSubalgebra) : (B ⊔ T).comap L.val = B.comap L.val ⊔ T.comap L.val := by
  apply Subalgebra.map_injective (f := L.val) Subtype.val_injective
  rw [map_sup_of_algHom, map_val_comap_val_of_le hB, map_val_comap_val_of_le hT, map_val_comap_val_of_le (sup_le hB hT)]

theorem map_comap_val_adjoin_of_forall_eq (L : IntermediateField k Ω) (Q : L →ₐ[k] Ω) {S : Set Ω} (hS : S ⊆ L)
    (hfix : ∀ f : L, (f : Ω) ∈ S → Q f = f) :
    ((Algebra.adjoin k S).comap L.val).map Q = Algebra.adjoin k S := by
  have hT : L.val '' (L.val ⁻¹' S) = S :=
    Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hS hx⟩, rfl⟩)
  have h1 : (Algebra.adjoin k S).comap L.val = Algebra.adjoin k (L.val ⁻¹' S) := by
    apply Subalgebra.map_injective (f := L.val) Subtype.val_injective
    rw [map_val_comap_val_of_le (Algebra.adjoin_le (fun x hx => hS hx)), AlgHom.map_adjoin, hT]
  rw [h1, AlgHom.map_adjoin]
  congr 1
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hfix y hy]
    exact hy
  · intro hz
    exact ⟨⟨z, hS hz⟩, hz, hfix _ hz⟩

end SubalgebraMapComap

theorem exists_isAffineModel_movedGround_centerLocalization {κ : Subfield Ω} {K L : IntermediateField k Ω} (hKL : K ≤ L) (Qk : K →ₐ[k] Ω) (Qb : L →ₐ[k] Ω)
    (hQ : ∀ f : K, Qb (inclusion hKL f) = Qk f)
    {S : Set Ω} (hSL : S ⊆ L) (hfix : ∀ f : L, (f : Ω) ∈ S → Qb f = f) (hS1 : ∀ s ∈ S, normValuation Ω s ≤ 1)
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    {B₀ : Subalgebra k Ω} (hB₀K : B₀ ≤ K.toSubalgebra)
    (hAff : IsAffineModel κ (normValuation Ω) L (B₀ ⊔ Algebra.adjoin k S))
    (hbd : ∀ f : K, (f : Ω) ∈ B₀ → normValuation Ω (Qk f) ≤ 1)
    (hunit : ∀ f : K, (f : Ω) ∈ B₀ → normValuation Ω (f : Ω) = 1 → normValuation Ω (Qk f) = 1)
    (Sg : Subalgebra k Ω) (hSg : (Sg : Set Ω) = centerLocalization (normValuation Ω) B₀) (E : Subalgebra k Ω)
    (hE : (E : Set Ω) = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : K => Qk f) '' {f | (f : Ω) ∈ Sg}) ⊔
      Algebra.adjoin k S)) :
    ∃ B : Subalgebra k Ω, IsAffineModel (Desingularization.LogResolution.PushedBall.movedGround κ Qb) (normValuation Ω) Qb.fieldRange B ∧ (E : Set Ω) = centerLocalization (normValuation Ω) B := by
  classical
  have hTL : Algebra.adjoin k S ≤ L.toSubalgebra := Algebra.adjoin_le fun x hx => hSL hx
  have hB₀L : B₀ ≤ L.toSubalgebra := fun x hx => hKL (hB₀K hx)
  have hmapB : (B₀.comap L.val).map Qb = (B₀.comap K.val).map Qk := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : (y : Ω) ∈ B₀ := hy
      exact ⟨⟨y, hB₀K hy'⟩, hy', (hQ ⟨y, hB₀K hy'⟩).symm.trans (congrArg Qb (Subtype.ext rfl))⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨inclusion hKL y, hy, hQ y⟩
  have hB₁ : ((B₀ ⊔ Algebra.adjoin k S).comap L.val).map Qb =
      (B₀.comap K.val).map Qk ⊔ Algebra.adjoin k S := by
    rw [SubalgebraMapComap.comap_val_sup_of_le hB₀L hTL, SubalgebraMapComap.map_sup_of_algHom, hmapB, SubalgebraMapComap.map_comap_val_adjoin_of_forall_eq L Qb hSL hfix]
  have hB₀'1 : ∀ x ∈ (B₀.comap K.val).map Qk, normValuation Ω x ≤ 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hbd y hy
  have hbdQ : ∀ f : L, (f : Ω) ∈ B₀ ⊔ Algebra.adjoin k S → ‖Qb f‖ ≤ 1 := by
    intro f hf
    have h : Qb f ∈ (B₀.comap K.val).map Qk ⊔ Algebra.adjoin k S := by
      rw [← hB₁]
      exact ⟨f, hf, rfl⟩
    have := sup_adjoin_le_one hw hB₀'1 hS1 _ h
    exact_mod_cast this
  refine ⟨_, isAffineModel_map Qb hAff hbdQ, ?_⟩
  rw [hB₁, hE]
  have hJ1 : (B₀.comap K.val).map Qk ≤
      Algebra.adjoin k ((fun f : K => Qk f) '' {f | (f : Ω) ∈ Sg}) := by
    rintro _ ⟨y, hy, rfl⟩
    refine Algebra.subset_adjoin ⟨y, ?_, rfl⟩
    have : (y : Ω) ∈ (Sg : Set Ω) := by
      rw [hSg]
      exact ⟨_, hy, 1, one_mem _, by simp, (div_one _).symm⟩
    exact this
  have hJ2 : Algebra.adjoin k ((fun f : K => Qk f) '' {f | (f : Ω) ∈ Sg}) ≤
      centerSubalgebra (normValuation Ω) ((B₀.comap K.val).map Qk) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf' : (f : Ω) ∈ centerLocalization (normValuation Ω) B₀ := by
      rw [← hSg]
      exact hf
    obtain ⟨g, hg, h, hh, h1, he⟩ := hf'
    have hgK : g ∈ K := hB₀K hg
    have hhK : h ∈ K := hB₀K hh
    have e : f = ⟨g, hgK⟩ / ⟨h, hhK⟩ := Subtype.ext he
    refine ⟨Qk ⟨g, hgK⟩, ⟨⟨g, hgK⟩, hg, rfl⟩, Qk ⟨h, hhK⟩, ⟨⟨h, hhK⟩, hh, rfl⟩,
      hunit ⟨h, hhK⟩ hh h1, ?_⟩
    show Qk f = _
    rw [e, map_div₀]
  exact congrArg (fun B : Subalgebra k Ω => (B : Set Ω)) (le_antisymm
    (centerSubalgebra_le_of_le_centerSubalgebra (sup_le (hJ2.trans (centerSubalgebra_mono le_sup_left)) (le_sup_right.trans (le_centerSubalgebra _))))
    (centerSubalgebra_mono (sup_le_sup_right hJ1 _)))

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
