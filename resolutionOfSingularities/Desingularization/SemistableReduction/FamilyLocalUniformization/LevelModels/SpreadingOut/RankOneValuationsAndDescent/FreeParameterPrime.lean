import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleIdealMap
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LogMonomials
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GoodChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FreeParameterPrime
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapAtPoint
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isDomain_and_isIntegrallyClosed_quotient_span (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonoidTermAlgebraIsIntegrallyClosed vk) {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (i : Fin c)
    (hQ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsPolytopeMonoid vk Q) (hli : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := k) e Q y W) (yP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e Q y W) (hyP : (yP : K) = y i) :
    IsDomain (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e Q y W ⧸ Ideal.span {yP}) ∧ IsIntegrallyClosed (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e Q y W ⧸ Ideal.span {yP}) := by
  classical
  let E := Fintype.equivFin {j : Fin c // j ≠ i}
  let ι : Fin (Fintype.card {j : Fin c // j ≠ i}) → Fin c := fun j' => (E.symm j').1
  have hι1 : Function.Injective ι := fun a b h => E.symm.injective (Subtype.ext h)
  have hι2 : ∀ j, ι j ≠ i := fun j => (E.symm j).2
  have hι3 : ∀ j, j ≠ i → ∃ j', ι j' = j := fun j hj => ⟨E ⟨j, hj⟩, by simp [ι]⟩
  have hIC : IsIntegrallyClosed (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e Q (y ∘ ι) W) :=
    hN K r _ d e Q (y ∘ ι) W hQ (Desingularization.SemistableReduction.LevelSubrings.LogMonomials.logMonomialsLinearIndependent_comp e Q y W hli ι hι1)
  have hle := Desingularization.SemistableReduction.LevelSubrings.LogMonomials.monoidTermAlgebra_comp_le (vk := vk) e Q y W ι
  let φ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e Q (y ∘ ι) W →+* (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) e Q y W ⧸ Ideal.span {yP}) :=
    (Ideal.Quotient.mk _).comp (Subalgebra.inclusion hle).toRingHom
  have hinj : Function.Injective φ := by
    rw [RingHom.injective_iff_map_eq_zero]
    intro x hx
    have hx' : Subalgebra.inclusion hle x ∈ Ideal.span {yP} := Ideal.Quotient.eq_zero_iff_mem.1 hx
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hx'
    have h1 : (x : K) = y i * (z : K) := by
      have := congrArg (Subtype.val) hz
      rw [← hyP, mul_comm]; exact this.symm
    exact Subtype.ext (Desingularization.SemistableReduction.LevelSubrings.LogMonomials.eq_zero_of_mem_monoidTermAlgebra_comp_of_eq_mul e Q y W i hli ι hι2 x z x.2 z.2 h1)
  have hsurj : Function.Surjective φ := by
    intro w
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨x₀, hx₀, z, hz, h⟩ := Desingularization.SemistableReduction.LevelSubrings.LogMonomials.exists_add_mul_of_mem_monoidTermAlgebra (vk := vk) e Q y W i ι hι3 p p.2
    refine ⟨⟨x₀, hx₀⟩, ?_⟩
    show Ideal.Quotient.mk _ (Subalgebra.inclusion hle ⟨x₀, hx₀⟩) = Ideal.Quotient.mk _ p
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
    refine ⟨-⟨z, hz⟩, Subtype.ext ?_⟩
    show -z * (yP : K) = x₀ - (p : K)
    rw [h, hyP]; ring
  let Φ := RingEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact ⟨Φ.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv Φ⟩

theorem freeParameterPrime_of_logChartNearGoodPoint (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonoidTermAlgebraIsIntegrallyClosed vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.FreeParameterPrime vk := by
  intro K _ _ π R hR C i f hf g hg hfg
  by_cases hy0 : C.y i = 0
  · left; rw [hy0, div_zero]; exact R.zero_mem
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  set m : K := algebraMap k K a₀ with hm
  have hmR : m ∈ R := R.algebraMap_mem (⟨a₀, (Valuation.mem_integer_iff _ _).2 hord.le⟩ : vk.integer)
  obtain ⟨f₀, hfA, hfU, hsub⟩ := hB.spread hRA (Set.finite_singleton m) (Set.singleton_subset_iff.mpr hmR)
  obtain ⟨hA'c, hA'spec⟩ := hB.away_chart hA hfA hfU.2.1
  have hRA' : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f₀) := by rw [hA'spec]; exact ⟨hRA, hfU⟩
  let π' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K := fun R' => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' {m}
  let C' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (π' R) := { C with bdry := ⟨a₀, ha₀Q, hord, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.RescaledTaylorMaps.radical_span R {m}⟩ }
  obtain ⟨s, hsA, hsU, a₀', hLC⟩ :=
    hG K π' (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f₀) R hA'c hRA' ⟨{m}, Set.finite_singleton m, hsub, fun _ _ => rfl⟩ C'
  obtain ⟨hBc, hBspec⟩ := hB.away_chart hA'c hsA hsU.2.1
  have hRB : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f₀) s) := by rw [hBspec]; exact ⟨hRA', hsU⟩
  set B := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away A f₀) s with hBdef
  obtain ⟨-, hQ, ⟨hPB, hEt⟩, hli, -⟩ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π' B C.e C.monoid C.y C.W a₀' := hLC
  have hloc := (hB.spec_iff.mp hRB).2
  obtain ⟨p, hp, hpU, -, -⟩ := hB.atPrime hloc.1 hRB
  letI : Algebra (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W) B := (Subalgebra.inclusion hPB).toRingHom.toAlgebra
  have : Algebra.Etale (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W) B := hEt
  have : Algebra.FiniteType vk.integer (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W) :=
    (Subalgebra.fg_iff_finiteType _).1 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monoidTermAlgebra_fg hM1 C.e hQ C.y C.W)
  let yP : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W := ⟨C.y i, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  obtain ⟨hD, hIC⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogMonomials.isDomain_and_isIntegrallyClosed_quotient_span hN C.e C.monoid C.y C.W i hQ hli yP rfl
  let yB : B := ⟨C.y i, hPB yP.2⟩
  have hJ : (Ideal.span {yP}).map (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W) B) = Ideal.span {yB} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have hyN : C.y i ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
    rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have hyp : yB ∈ p := (hpU yB).2 hyN.2
  obtain ⟨a, haB, b, hbB, hbU, rfl⟩ := hloc.2 f hf
  obtain ⟨a', haB', b', hbB', hbU', rfl⟩ := hloc.2 g hg
  obtain ⟨a'', haB'', b'', hbB'', hbU'', h3⟩ := hloc.2 _ hfg
  have key : (⟨b'', hbB''⟩ : B) * ((⟨a, haB⟩ : B) * ⟨a', haB'⟩) ∈
      (Ideal.span {yP}).map (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W) B) := by
    rw [hJ, Ideal.mem_span_singleton']
    refine ⟨⟨a'', haB''⟩ * ⟨b, hbB⟩ * ⟨b', hbB'⟩, Subtype.ext ?_⟩
    show a'' * b * b' * C.y i = b'' * (a * a')
    have hb0 := hbU.2.1; have hb0' := hbU'.2.1; have hb0'' := hbU''.2.1
    field_simp at h3
    linear_combination -h3
  obtain ⟨t, ht, h4⟩ := Desingularization.SemistableReduction.LevelSubrings.LogMonomials.exists_not_mem_mul_mem_map_of_etale vk (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W) B (Ideal.span {yP}) p
    (by rw [hJ, Ideal.span_singleton_le_iff_mem]; exact hyp) ⟨a, haB⟩ ⟨a', haB'⟩ ⟨b'', hbB''⟩
    (fun h => (hpU _).1 h hbU'') key
  have htU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (t : K) := by
    by_contra h; exact ht ((hpU t).2 h)
  rw [hJ, Ideal.mem_span_singleton', Ideal.mem_span_singleton'] at h4
  have fin : ∀ (a b : K) (z : B), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b → (z : K) * C.y i = t * a → a / b / C.y i ∈ R := by
    intro a b z hbU hz
    have : a / b / C.y i = z * (t : K)⁻¹ * b⁻¹ := by
      have h1 := htU.2.1; have h2 := hbU.2.1
      field_simp
      linear_combination -hz
    rw [this]
    exact R.mul_mem (R.mul_mem (hloc.1 z.2) htU.2.2) hbU.2.2
  rcases h4 with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact Or.inl (fin a b z hbU (congrArg Subtype.val hz))
  · exact Or.inr (fin a' b' z hbU' (congrArg Subtype.val hz))

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogMonomials

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
theorem freeParameterPrime_valuation {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.FreeParameterPrime g.vE := by
  haveI : IsAlgClosed g.Eb := g.ground.1
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogMonomials.freeParameterPrime_of_logChartNearGoodPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logChartNearGoodPoint_valuedGround g) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebraIsIntegrallyClosed_of_perfectBaseField g.Eb) Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
