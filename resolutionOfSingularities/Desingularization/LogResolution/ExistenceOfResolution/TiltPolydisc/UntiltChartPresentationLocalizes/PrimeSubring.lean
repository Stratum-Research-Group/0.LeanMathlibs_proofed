import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealIntegralClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.PrimeSubring
section
universe u

section
variable {K : Type u} [Field K]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.primeSubring (K : Type u) [Field K] : Type u := (⊥ : Subalgebra ℤ K)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.isNoetherianRing_primeSubring : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.primeSubring K) := by
  refine isNoetherianRing_of_surjective ℤ _ (algebraMap ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.primeSubring K)) ?_
  rintro ⟨x, hx⟩
  obtain ⟨n, hn⟩ := Algebra.mem_bot.1 hx
  exact ⟨n, Subtype.ext hn⟩

variable {Λ : Type u} [CommRing Λ] [Algebra Λ K]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.toPrimeSubringAlgebra (R : Subalgebra Λ K) : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.primeSubring K) K :=
  { R.toSubring with
    algebraMap_mem' := fun x => by
      obtain ⟨n, hn⟩ := Algebra.mem_bot.1 x.2
      show (x : K) ∈ R
      rw [← hn, eq_intCast]
      exact intCast_mem R n }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.mem_span_of_subset {k k' : Type u} [CommRing k] [CommRing k'] [Algebra k K] [Algebra k' K] {R : Subalgebra k K}
    {R' : Subalgebra k' K} (h : ∀ x ∈ R, x ∈ R') (S : Set K) :
    ∀ x ∈ Submodule.span R S, x ∈ Submodule.span R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a =>
    have := Submodule.smul_mem _ (⟨r, h r r.2⟩ : R') a
    rw [Subalgebra.smul_def] at this ⊢
    exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.mem_span_pow_of_subset {k k' : Type u} [CommRing k] [CommRing k'] [Algebra k K] [Algebra k' K] {R : Subalgebra k K}
    {R' : Subalgebra k' K} (h : ∀ x ∈ R, x ∈ R') (S : Set K) (i : ℕ) :
    ∀ x ∈ (Submodule.span R S ^ i : Submodule R K), x ∈ (Submodule.span R' S ^ i : Submodule R' K) := by
  rw [Submodule.span_pow, Submodule.span_pow]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.mem_span_of_subset h _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.idealIntegralClosure_subset {k k' : Type u} [CommRing k] [CommRing k'] [Algebra k K] [Algebra k' K] {R : Subalgebra k K}
    {R' : Subalgebra k' K} (h : ∀ x ∈ R, x ∈ R') (I : Set K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R I ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R' I := by
  rintro f ⟨n, c, hn, hc, e⟩
  exact ⟨n, c, hn, fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.mem_span_pow_of_subset h I i _ (hc i), e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.idealIntegralClosure_pow_subset {k k' : Type u} [CommRing k] [CommRing k'] [Algebra k K] [Algebra k' K] {R : Subalgebra k K}
    {R' : Subalgebra k' K} (h : ∀ x ∈ R, x ∈ R') (h' : ∀ x ∈ R', x ∈ R) (T : Set K) (m : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R T ^ m : Submodule R K) : Set K) ⊆
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R' ((Submodule.span R' T ^ m : Submodule R' K) : Set K) := by
  have e : ((Submodule.span R T ^ m : Submodule R K) : Set K) =
      ((Submodule.span R' T ^ m : Submodule R' K) : Set K) :=
    Set.ext fun x => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.mem_span_pow_of_subset h T m x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.mem_span_pow_of_subset h' T m x⟩
  rw [e]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.idealIntegralClosure_subset h _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.mul_mem_idealIntegralClosure_pow {R : Subalgebra Λ K} {T : Set K} {m n : ℕ} {a b : K}
    (ha : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R T ^ m : Submodule R K) : Set K))
    (hb : b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R T ^ n : Submodule R K) : Set K)) :
    a * b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R T ^ (m + n) : Submodule R K) : Set K) := by
  have h1 : ∀ x ∈ R, x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.toPrimeSubringAlgebra R := fun x hx => hx
  have h2 : ∀ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.toPrimeSubringAlgebra R, x ∈ R := fun x hx => hx
  have ha0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.idealIntegralClosure_pow_subset h1 h2 T m ha
  have hb0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.idealIntegralClosure_pow_subset h1 h2 T n hb
  have hab := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties.mul_mem_idealIntegralClosure_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.primeSubring K)) ha0 hb0
  rw [Submodule.span_eq, Submodule.span_eq, ← pow_add] at hab
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.idealIntegralClosure_pow_subset h2 h1 T (m + n) hab
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltChartPresentationLocalizes.PrimeSubring
