import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.FractionChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UnitMulMonomialOfNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u
variable {Λ D : Type u} [CommRing Λ] [CommRing D] [IsDomain D] [Algebra Λ D] {n : ℕ}
  {𝒟 : (Fin n → ℤ) → Submodule Λ D}

theorem isHomogeneous_fractionChart (h : IsWeakGrading 𝒟) : (fractionGrading 𝒟 h).IsHomogeneous (fractionChart Λ D) := by
  rintro _ ⟨a, rfl⟩
  refine Submodule.iSup_induction 𝒟 (motive := fun a => algebraMap D (FractionRing D) a ∈
    ⨆ l, (fractionGrading 𝒟 h).pc l ⊓ Subalgebra.toSubmodule (fractionChart Λ D)) (h.top a) ?_ ?_ ?_
  · intro l d hd
    exact Submodule.mem_iSup_of_mem l ⟨algebraMap_mem_fractionGrading_piece h hd, AlgHom.mem_range_self _ d⟩
  · simp
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

variable {K : Type u} [Field K] [Algebra Λ K]

theorem spanIn_mono {R R' : Subalgebra Λ K} (hle : R ≤ R') {S : Set K} :
    spanIn R S ⊆ spanIn R' S := by
  intro f hf
  refine Submodule.span_induction (p := fun f _ => f ∈ spanIn R' S)
    (fun x hx => Submodule.subset_span hx)
    (zero_mem _) (fun _ _ _ _ hx hy => add_mem hx hy) (fun r x _ hx => ?_) hf
  have : r • x = (⟨r, hle r.2⟩ : R') • x := by simp [Subalgebra.smul_def]
  rw [this]
  exact Submodule.smul_mem _ _ hx

theorem pullback_spanIn_singleton {W : PointSpace Λ K} {R : Subalgebra Λ K} (hR : R ∈ W) (x : K) :
    pullback W (fun R => spanIn R {x}) R = spanIn R {x} := by
  apply Set.Subset.antisymm
  · change ((Submodule.span R _ : Submodule R K) : Set K) ⊆ _
    intro f hf
    refine (Submodule.span_le (p := Submodule.span R {x})).2 ?_ hf
    rintro y ⟨R₀, -, hdom, hy⟩
    exact spanIn_mono hdom.1 hy
  · intro f hf
    refine (Submodule.span_le (p := Submodule.span R {f | ∃ R₀ ∈ W, Dominates R R₀ ∧
      f ∈ spanIn R₀ {x}})).2 ?_ hf
    rintro y rfl
    exact Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, Submodule.subset_span rfl⟩

theorem ne_zero_of_isSncAtPrime {g : D} (hsnc : ∀ (Q : Ideal D) [Q.IsPrime], IsSncAtPrime Q g) : g ≠ 0 := by
  intro hg
  obtain ⟨hreg, s, x, α, hx, -, hspan⟩ := hsnc ⊥
  have : IsDomain (Localization.AtPrime (⊥ : Ideal D)) :=
    Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  apply IsUnitMulMonomialOfNormGe.prod_pow_ne_zero x hx α
  rw [hg, map_zero, Ideal.span_singleton_eq_bot.mpr rfl, eq_comm,
    Ideal.span_singleton_eq_bot] at hspan
  exact hspan

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
