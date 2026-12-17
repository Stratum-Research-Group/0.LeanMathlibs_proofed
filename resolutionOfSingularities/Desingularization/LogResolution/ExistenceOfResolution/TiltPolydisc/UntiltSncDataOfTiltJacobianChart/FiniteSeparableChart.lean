import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartSection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Mathlib.FieldTheory.SeparableClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.FiniteSeparableChart
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.finite_separable_of_chart {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    {B LL : Type u} [CommRing B] [IsDomain B] [Field LL] [Algebra B LL] [IsFractionRing B LL]
    (ψ : S' →+* B) (ιK : K →+* LL)
    (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
    (hfin : ∃ algΛ' : Λ →+* S', algΛ'.FiniteType ∧ L.Φ.comp D.algΛ = algΛ')
    (hloc : ∀ b : B, ∃ y m : S', IsUnit (ψ m) ∧ ψ m * b = ψ y)
    (hsep : ∀ b : B, ∃ f : Polynomial D.S, f.leadingCoeff ∉ Ideal.span {D.C.equation p} ∧
      (f.map (ψ.comp L.Φ)).eval b = 0 ∧ (f.map ((algebraMap B LL).comp (ψ.comp L.Φ))).Separable) :
    letI := ιK.toAlgebra; FiniteDimensional K LL ∧ Algebra.IsSeparable K LL := by
  letI := ιK.toAlgebra
  have hρ : ∀ s : D.S, ιK (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSection D hι s) = algebraMap B LL (ψ (L.Φ s)) := by
    intro s
    obtain ⟨x, hx, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_chartSection_eq D hι s
    rw [he]; exact hιK x s hx
  have hcomp : ιK.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSection D hι) = (algebraMap B LL).comp (ψ.comp L.Φ) := by
    ext s; exact hρ s
  have hsepB : ∀ b : B, IsSeparable K (algebraMap B LL b) := by
    intro b
    obtain ⟨f, hlc, hev, hs⟩ := hsep b
    set g := f.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSection D hι) with hgdef
    have hgmap : g.map ιK = f.map ((algebraMap B LL).comp (ψ.comp L.Φ)) := by
      rw [hgdef, Polynomial.map_map, hcomp]
    have hg0 : g ≠ 0 := by
      intro h0
      have hc : g.coeff f.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [hgdef, Polynomial.coeff_map] at hc
      obtain ⟨x, hx, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_chartSection_eq D hι f.leadingCoeff
      have hx0 : (x : K) = 0 := by rw [← he]; exact hc
      have : x = 0 := Subtype.ext hx0
      rw [this, map_zero] at hx
      exact hlc (Ideal.Quotient.eq_zero_iff_mem.1 hx.symm)
    have hroot : Polynomial.aeval (algebraMap B LL b) g = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      change Polynomial.eval _ (g.map ιK) = 0
      rw [hgmap, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom, hev, map_zero]
    have hgs : g.Separable := by
      rw [← Polynomial.separable_map ιK, hgmap]; exact hs
    exact hgs.of_dvd (minpoly.dvd K _ hroot)
  obtain ⟨algΛ', hft, hΦ⟩ := hfin
  letI : Algebra Λ S' := algΛ'.toAlgebra
  obtain ⟨G, hG⟩ := hft.out
  set E : IntermediateField K LL := IntermediateField.adjoin K ((fun y => algebraMap B LL (ψ y)) '' (G : Set S'))
  let M : Subalgebra Λ S' :=
    { (E.toSubalgebra.toSubring.comap ((algebraMap B LL).comp ψ)) with
      algebraMap_mem' := fun a => by
        change algebraMap B LL (ψ (algΛ' a)) ∈ E
        rw [← hΦ, RingHom.comp_apply, ← hρ]
        exact E.algebraMap_mem _ }
  have hGM : Algebra.adjoin Λ (G : Set S') ≤ M := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    exact IntermediateField.subset_adjoin K _ ⟨y, hy, rfl⟩
  have hyE : ∀ y : S', algebraMap B LL (ψ y) ∈ E := fun y => hGM (by rw [hG]; trivial)
  have hbE : ∀ b : B, algebraMap B LL b ∈ E := by
    intro b
    obtain ⟨y, m, hu, hm⟩ := hloc b
    have hm0 : algebraMap B LL (ψ m) ≠ 0 :=
      fun h => hu.ne_zero ((IsFractionRing.injective B LL) (by rw [h, map_zero]))
    have : algebraMap B LL b = algebraMap B LL (ψ y) / algebraMap B LL (ψ m) := by
      rw [eq_div_iff hm0, ← map_mul, mul_comm, hm]
    rw [this]; exact div_mem (hyE y) (hyE m)
  have hEtop : E = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    exact div_mem (hbE a) (hbE c)
  have hsc : separableClosure K LL = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    exact div_mem ((mem_separableClosure_iff).2 (hsepB a)) ((mem_separableClosure_iff).2 (hsepB c))
  have hsepLL : Algebra.IsSeparable K LL := (separableClosure.eq_top_iff K LL).1 hsc
  refine ⟨?_, hsepLL⟩
  have hfd : FiniteDimensional K E := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨y, -, rfl⟩
    exact (hsepB (ψ y)).isIntegral
  rw [hEtop] at hfd
  exact (IntermediateField.topEquiv (F := K) (E := LL)).toLinearEquiv.finiteDimensional

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_mul_eq_of_isLocalizedQuotientHom {S' B : Type u} [CommRing S'] [CommRing B] [IsLocalRing B] {a : S'} {z : Ideal S'}
    {ψ : S' →+* B} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z ψ) : ∀ b : B, ∃ y m : S', IsUnit (ψ m) ∧ ψ m * b = ψ y := by
  intro b
  obtain ⟨y, m, hm, he⟩ := h.2.1 b
  exact ⟨y, m, h.2.2.1 m hm, he⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.FiniteSeparableChart
