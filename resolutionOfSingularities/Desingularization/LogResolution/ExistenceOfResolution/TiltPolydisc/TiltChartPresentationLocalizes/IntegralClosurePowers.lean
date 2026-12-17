import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersRingEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.IntegralClosurePowers
section
open IsLocalRing
universe u

variable {p : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (h : S') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n (Localization.Away h) where
  xs := C'.xs
  τ := (algebraMap S' (Localization.Away h)).comp C'.τ
  etale := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.formallyEtale_essFiniteType_comp_localization_away C'.τ C'.etale C'.eft h).1
  eft := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.formallyEtale_essFiniteType_comp_localization_away C'.τ C'.etale C'.eft h).2
  α := C'.α
  α_pos := C'.α_pos
  α_zero := C'.α_zero
  g := algebraMap S' _ C'.g

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway_coord {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (h : S') (i : Fin n) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway C' h).coord i = algebraMap S' _ (C'.coord i) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway_equation {n : ℕ} {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (h : S') :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway C' h).equation p = algebraMap S' _ (C'.equation p) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
  rw [map_sub, map_mul, map_prod, map_natCast]
  simp only [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartAway_coord]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.tilt_equation_eq_map {n : ℕ} {S' S'' : Type u} [CommRing S'] [CommRing S''] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'')
    (f : S' →+* S'') : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C'').equation p = f ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartHomMap {n n' : ℕ} {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (f : S' →+* S'') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'')
    (hxs : C''.xs = C'.xs) (ht : ∀ l, C''.coord l = f (C'.coord l)) (hα : C''.α = C'.α)
    (hF : C''.equation p = f (C'.equation p)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C'' where
  Φ := f.comp L.Φ
  a := L.a
  a_zero := fun i l hl => L.a_zero i l (by rw [← hxs]; exact hl)
  u := fun i => f (L.u i)
  u_unit := fun i => (L.u_unit i).map f
  hx := fun i hi => by
    rw [RingHom.comp_apply, L.hx i hi, map_mul, map_prod]
    simp only [map_pow, ht]
  v := f L.v
  v_unit := L.v_unit.map f
  map_relation := by rw [RingHom.comp_apply, L.map_relation, map_mul, hF]
  wπ := f L.wπ
  wπ_unit := L.wπ_unit.map f
  hπ := by
    rw [RingHom.comp_apply, L.hπ, map_mul, map_prod]
    simp only [map_pow, ht, hα]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartHomMap_map {n n' : ℕ} {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (f : S' →+* S'') (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'')
    (hxs : C''.xs = C'.xs) (ht : ∀ l, C''.coord l = f (C'.coord l)) (hα : C''.α = C'.α)
    (hF : C''.equation p = f (C'.equation p)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.logChartHomMap L f C'' hxs ht hα hF).Φ = f.comp L.Φ := rfl

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.mul_mem_idealIntegralClosure_pow (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {R : Subalgebra k K} {T : Set K} {m j : ℕ} {x y : K}
    (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R T ^ m : Submodule R K) : Set K))
    (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R T ^ j : Submodule R K) : Set K)) :
    x * y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R T ^ (m + j) : Submodule R K) : Set K) := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.mul_mem_idealIntegralClosure_mul hB hx hy
  rwa [Submodule.span_eq, Submodule.span_eq, ← pow_add] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.one_mem_idealIntegralClosure_pow_zero (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (R : Subalgebra k K) (T : Set K) :
    (1 : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R T ^ 0 : Submodule R K) : Set K) := by
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.spanIn_idealIntegralClosure_and_idempotent hB).2.2.1 (Submodule.subset_span ?_)
  rw [pow_zero]
  exact Submodule.mem_one.2 ⟨1, map_one _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.pow_mem_idealIntegralClosure_pow (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {R : Subalgebra k K} {T : Set K} {j : ℕ} {y : K}
    (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R T ^ j : Submodule R K) : Set K)) (e : ℕ) :
    y ^ e ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R T ^ (j * e) : Submodule R K) : Set K) := by
  induction e with
  | zero => simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.one_mem_idealIntegralClosure_pow_zero hB R T
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.mul_mem_idealIntegralClosure_pow hB ih hy

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.IntegralClosurePowers
