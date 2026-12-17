import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.PlacesAndEmbeddings.PlacesAtRamifiedLevelsDefs
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.CenterOfIntegralClosure
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PlaceInducedByEmbeddingOfPrimesConjugate
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings IsLocalRing

theorem exists_algebraMap_eq_iff_valuation_le_one {O E' O' : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E'] [Algebra O E']
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Algebra O' E'] [IsScalarTower O O' E']
    [IsFractionRing O' E'] (w : Valuation E' ℝ≥0) (hinj : Function.Injective (algebraMap O E'))
    (hw : ∀ a : O, w (algebraMap O E' a) ≤ 1) (halg : ∀ x : E', IsAlgebraic O x)
    (key : ∀ y : O', IsIntegral O (algebraMap O' E' y) → (w (algebraMap O' E' y) < 1 ↔ y ∈ maximalIdeal O')) (x : E') :
    (∃ y : O', algebraMap O' E' y = x) ↔ w x ≤ 1 := by
  have hic : ∀ b : integralClosure O E', ∃ y : O', algebraMap O' E' y = (b : E') := fun b =>
    IsIntegrallyClosed.isIntegral_iff.1 (b.2.tower_top)
  have hunit : ∀ (b : integralClosure O E') (yb : O'), algebraMap O' E' yb = (b : E') → w (b : E') = 1 → yb ∉ maximalIdeal O' := by
    intro b yb hyb hb h
    have h1 := (key yb (hyb ▸ b.2)).2 h
    rw [hyb, hb] at h1
    exact lt_irrefl _ h1
  constructor
  · rintro ⟨y, rfl⟩
    by_contra hcon
    have hcon' : 1 < w (algebraMap O' E' y) := not_le.1 hcon
    have hx0 : algebraMap O' E' y ≠ 0 := by
      intro h
      rw [h, map_zero] at hcon'
      exact absurd hcon' (by simp)
    have hinv : w (algebraMap O' E' y)⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hcon'
    obtain ⟨a, b, hb, hab⟩ := Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.exists_mul_eq_of_isAlgebraic w hinj hw (halg (algebraMap O' E' y)⁻¹) hinv.le
    obtain ⟨ya, hya⟩ := hic a
    obtain ⟨yb, hyb⟩ := hic b
    have ha1 : w (a : E') < 1 := by rw [← hab, map_mul, hb, mul_one]; exact hinv
    have hyam : ya ∈ maximalIdeal O' := (key ya (hya ▸ a.2)).1 (hya ▸ ha1)
    have hyy : yb = y * ya := by
      apply IsFractionRing.injective O' E'
      rw [map_mul, hya, hyb, ← hab, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
    exact hunit b yb hyb hb (hyy ▸ Ideal.mul_mem_left _ _ hyam)
  · intro hx1
    obtain ⟨a, b, hb, hab⟩ := Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.exists_mul_eq_of_isAlgebraic w hinj hw (halg x) hx1
    obtain ⟨ya, hya⟩ := hic a
    obtain ⟨yb, hyb⟩ := hic b
    have hu : IsUnit yb := by
      by_contra h
      exact hunit b yb hyb hb ((mem_maximalIdeal _).2 h)
    obtain ⟨u, rfl⟩ := hu
    refine ⟨ya * ↑u⁻¹, ?_⟩
    have h1 : algebraMap O' E' (↑u : O') * algebraMap O' E' (↑u⁻¹ : O') = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [map_mul, hya, ← hab, hyb.symm, mul_assoc, h1, mul_one]

theorem exists_embedding_centered_at_maximalIdeal_of_normal (hPC : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PrimesConjugateInNormalExtension.{u}) {O F E' O' N Ω : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Field E'] [Algebra F E']
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Algebra O' E']
    [IsLocalHom (algebraMap O O')]
    [Field N] [Algebra F N] [Algebra E' N] [IsScalarTower F E' N] [FiniteDimensional F N] [Normal F N]
    [Algebra O N] [IsScalarTower O F N] [Algebra O' N] [IsScalarTower O' E' N] [IsScalarTower O O' N]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (v : Valuation Ω ℝ≥0)
    (hinj : Function.Injective (algebraMap O' E'))
    (hv : ∀ a : O, v (algebraMap F Ω (algebraMap O F a)) ≤ 1 ∧
      (v (algebraMap F Ω (algebraMap O F a)) < 1 ↔ a ∈ maximalIdeal O)) :
    ∃ τ : E' →ₐ[F] Ω, ∀ y : O', IsIntegral O (algebraMap O' N y) →
      (v (τ (algebraMap O' E' y)) < 1 ↔ y ∈ maximalIdeal O') := by
  classical
  let θ₀ : N →ₐ[F] Ω := IsAlgClosed.lift
  let v₀ : Valuation N ℝ≥0 := v.comap (θ₀ : N →+* Ω)
  have hθ : ∀ a : O, θ₀ (algebraMap O N a) = algebraMap F Ω (algebraMap O F a) := fun a => by
    rw [IsScalarTower.algebraMap_apply O F N, θ₀.commutes]
  have hv₀ : ∀ a : O, v₀ (algebraMap O N a) ≤ 1 := fun a => by
    show v (θ₀ _) ≤ 1
    rw [hθ]; exact (hv a).1
  have hinjN : Function.Injective (algebraMap O' N) := by
    rw [IsScalarTower.algebraMap_eq O' E' N]
    exact (algebraMap E' N).injective.comp hinj
  obtain ⟨M, hMmax, hM⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure O' N) (maximalIdeal O') (by
    intro x hx
    have h0 : algebraMap O' N x = 0 := congrArg Subtype.val (RingHom.mem_ker.1 hx)
    rw [(map_eq_zero_iff _ hinjN).1 h0]
    exact zero_mem _)
  have hMp : M.IsPrime := hMmax.isPrime
  let f : integralClosure O N →+* integralClosure O' N :=
    ((integralClosure O N).val : integralClosure O N →+* N).codRestrict (integralClosure O' N) (fun b => b.2.tower_top)
  have hQ₁ : (M.comap f).IsPrime := Ideal.comap_isPrime f M
  have hfy : ∀ (y : O') (hy : IsIntegral O (algebraMap O' N y)), (⟨algebraMap O' N y, hy⟩ : integralClosure O N) ∈ M.comap f ↔ y ∈ maximalIdeal O' := by
    intro y hy
    rw [← hM, Ideal.mem_comap, Ideal.mem_comap]
    exact Iff.rfl
  have hcomap : (Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.centerIntegralClosure v₀ hv₀).comap (algebraMap O (integralClosure O N)) = (M.comap f).comap (algebraMap O (integralClosure O N)) := by
    ext a
    have h1 : a ∈ (Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.centerIntegralClosure v₀ hv₀).comap (algebraMap O (integralClosure O N)) ↔ a ∈ maximalIdeal O := by
      rw [← (hv a).2, ← hθ]
      exact Iff.rfl
    have hia : IsIntegral O (algebraMap O' N (algebraMap O O' a)) := by
      rw [← IsScalarTower.algebraMap_apply O O' N]; exact isIntegral_algebraMap
    have h2 : a ∈ (M.comap f).comap (algebraMap O (integralClosure O N)) ↔ algebraMap O O' a ∈ maximalIdeal O' := by
      rw [← hfy _ hia, Ideal.mem_comap]
      have : algebraMap O (integralClosure O N) a = ⟨algebraMap O' N (algebraMap O O' a), hia⟩ :=
        Subtype.ext (IsScalarTower.algebraMap_apply O O' N a)
      rw [this]
    rw [h1, h2, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
  obtain ⟨σ, hσ⟩ := hPC O F N (Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.centerIntegralClosure v₀ hv₀) (M.comap f) inferInstance hQ₁ hcomap
  refine ⟨(θ₀.comp (σ : N →ₐ[F] N)).comp (IsScalarTower.toAlgHom F E' N), fun y hy => ?_⟩
  have hσy : IsIntegral O (σ (algebraMap O' N y)) := by
    have := hy.map ((σ : N →ₐ[F] N).restrictScalars O)
    exact this
  rw [← hfy y hy, hσ ⟨_, hy⟩ ⟨_, hσy⟩ rfl, Desingularization.SemistableReduction.SemistableCharts.CenterIntegralClosure.mem_centerIntegralClosure_iff]
  show v (θ₀ (σ (algebraMap E' N (algebraMap O' E' y)))) < 1 ↔ v (θ₀ (σ (algebraMap O' N y))) < 1
  rw [← IsScalarTower.algebraMap_apply O' E' N]

theorem exists_finite_normal_extension (F E' : Type u) [Field F] [Field E'] [Algebra F E'] [FiniteDimensional F E'] :
    ∃ (N : Type u) (_ : Field N) (_ : Algebra F N) (_ : Algebra E' N) (_ : IsScalarTower F E' N) (_ : FiniteDimensional F N),
      Normal F N :=
  ⟨IntermediateField.normalClosure F E' (AlgebraicClosure E'), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

theorem exists_embedding_centered_at_maximalIdeal (hPC : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PrimesConjugateInNormalExtension.{u}) {O F E' O' Ω : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Field E'] [Algebra F E'] [FiniteDimensional F E']
    [Algebra O E'] [IsScalarTower O F E']
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Algebra O' E'] [IsScalarTower O O' E']
    [IsLocalHom (algebraMap O O')]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (v : Valuation Ω ℝ≥0)
    (hinj : Function.Injective (algebraMap O' E'))
    (hv : ∀ a : O, v (algebraMap F Ω (algebraMap O F a)) ≤ 1 ∧
      (v (algebraMap F Ω (algebraMap O F a)) < 1 ↔ a ∈ maximalIdeal O)) :
    ∃ τ : E' →ₐ[F] Ω, ∀ y : O', IsIntegral O (algebraMap O' E' y) →
      (v (τ (algebraMap O' E' y)) < 1 ↔ y ∈ maximalIdeal O') := by
  obtain ⟨N, _, _, _, _, _, _⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PlaceInducedByEmbeddingOfPrimesConjugate.exists_finite_normal_extension F E'
  let _ : Algebra O N := ((algebraMap F N).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra O' N := ((algebraMap E' N).comp (algebraMap O' E')).toAlgebra
  have : IsScalarTower O' E' N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O E' N := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap F N (algebraMap O F a) = algebraMap E' N (algebraMap O E' a)
    rw [IsScalarTower.algebraMap_apply O F E', ← IsScalarTower.algebraMap_apply F E' N]
  have : IsScalarTower O O' N := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap O N a = algebraMap E' N (algebraMap O' E' (algebraMap O O' a))
    rw [← IsScalarTower.algebraMap_apply O O' E', ← IsScalarTower.algebraMap_apply O E' N]
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PlaceInducedByEmbeddingOfPrimesConjugate.exists_embedding_centered_at_maximalIdeal_of_normal hPC (N := N) v hinj hv
  exact ⟨τ, fun y hy => hτ y (hy.map (IsScalarTower.toAlgHom O E' N))⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PlaceInducedByEmbeddingOfPrimesConjugate

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem place_induced_by_embedding_of_primes_conjugate : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PlaceInducedByEmbeddingOfPrimesConjugate.{u} := by
  intro hPC k _ F _ _ O _ _ _ _ _ _ _ g ι hG E' _ _ _ O' _ _ _ _ e hP
  obtain ⟨he, hfrac, hcompat, hloc⟩ := hP
  let φ : F →+* g.Eb := IsFractionRing.lift (K := F) (g := (ι : O →+* g.Eb)) hG.1
  let _ : Algebra F g.Eb := φ.toAlgebra
  have hφ : ∀ a : O, algebraMap F g.Eb (algebraMap O F a) = ι a := fun a => IsFractionRing.lift_algebraMap hG.1 a
  let _ : Algebra O E' := ((algebraMap F E').comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra O' E' := e.toAlgebra
  have : IsScalarTower O O' E' := IsScalarTower.of_algebraMap_eq fun a => (hcompat a).symm
  have : FaithfulSMul O' E' := (faithfulSMul_iff_algebraMap_injective O' E').2 he
  have : IsFractionRing O' E' := IsFractionRing.of_field O' E' fun z => by
    obtain ⟨a, b, -, h⟩ := hfrac z
    exact ⟨a, b, h⟩
  have : IsAlgClosed g.Eb := g.ground.1
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PlaceInducedByEmbeddingOfPrimesConjugate.exists_embedding_centered_at_maximalIdeal hPC (O := O) (F := F) (E' := E') (O' := O') g.vE he
    (fun a => by rw [hφ]; exact hG.2.2.1 a)
  have hτO : ∀ a : O, τ (algebraMap O E' a) = ι a := fun a => by
    rw [IsScalarTower.algebraMap_apply O F E', τ.commutes]; exact hφ a
  refine ⟨(τ : E' →+* g.Eb), fun a => hτO a, fun x => ?_⟩
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.PlaceInducedByEmbeddingOfPrimesConjugate.exists_algebraMap_eq_iff_valuation_le_one (O := O) (O' := O') (g.vE.comap (τ : E' →+* g.Eb)) ?_ ?_ ?_ hτ x
  · rw [IsScalarTower.algebraMap_eq O F E']
    exact (algebraMap F E').injective.comp (IsFractionRing.injective O F)
  · intro a
    show g.vE (τ (algebraMap O E' a)) ≤ 1
    rw [hτO]; exact (hG.2.2.1 a).1
  · intro x
    exact (IsFractionRing.isAlgebraic_iff O F E').2 (Algebra.IsAlgebraic.isAlgebraic x)

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
