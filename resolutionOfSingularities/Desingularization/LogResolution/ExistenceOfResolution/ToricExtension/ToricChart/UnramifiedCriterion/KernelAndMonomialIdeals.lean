import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CharacteristicZeroCase
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicClosure
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicIndependence
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.EtaleHypotheses
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.MonoidAlgebraDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ComapMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationQuotientLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.KernelAndMonomialIdeals
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.monomialIdeal_empty (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (T : Type u) [CommRing T]
    [Algebra (AddMonoidAlgebra k Q) T] : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal k Q T ∅ = ⊥ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialIdeal; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.isMonoidIdeal_empty {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q ∅ :=
  ⟨Set.empty_subset _, fun _ ha => ha.elim⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.algebraMap_eq_toricConst (k : Type u) [CommRing k] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (a : k) :
    algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) a = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q c a := by
  rw [MvPolynomial.algebraMap_apply]
  rfl

variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.ker_eq_of_trdeg_eq_add_one [IsDomain k] [CharZero k] {R A : Subalgebra k K} [IsLocalRing R] (hfrac : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A) {m : ℕ}
    (htr : Algebra.trdeg k K = m) {r c : ℕ} (hrc : r + c = m + 1) {Q : AddSubmonoid (Fin r → ℤ)} (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q)
    {e : Fin r → Kˣ} {S : Type u} [CommRing S] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S] (hnoeth : IsNoetherianRing S)
    (het : Algebra.Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S)
    (hcl : ∀ (T : Type u) [CommRing T] [IsDomain T] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) T] (f : S →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c] T) (x : S),
      IsAlgebraic (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (f x))
    (σ : S →+* K) (hσR : ∀ x, σ x ∈ R) (hA : ∀ a ∈ A, ∃ x, σ x = a)
    (hconst : ∀ a : k, σ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q c a)) = algebraMap k K a)
    (hmono : ∀ q : Q, σ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q : Fin r → ℤ))
    {p : ℕ} (hp : p.Prime) (hPU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p) {α : Fin r → ℤ} (hα : α ∈ Q) (hαR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R)
    (hpR : (p : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R) {G : S} (hG : G ∈ Ideal.span {algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c ⟨α, hα⟩)})
    (hpG : σ ((p : S) - G) = 0) :
    ∀ x : S, σ x = 0 → ∃ t : S, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (σ t) ∧ t * x ∈ Ideal.span {(p : S) - G} := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.monoidAlgebraAlgebra k Q c S
  set z := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.comapMaximalIdeal σ hσR with hz
  have hE := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.etaleToricBoundaryHypotheses_of_unramified hQ σ hσR hmono hp hPU het hα hαR hG (by rw [hpG]; exact ⟨R.zero_mem, fun hu => hu.2.1 rfl⟩)
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.flatHypothesesOfEtaleHypotheses k Q c (p : k) S z _ hE
  obtain ⟨hdom, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.quotientIsDomainWithMonomialValuations k Q (p : k) S z _ hC
  have hA1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.quotientMonomialIdealProperties k Q (p : k) S z _ hC).1 ∅ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.isMonoidIdeal_empty Q)
  have hE0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.etaleToricBoundaryHypotheses_of_unramified hQ σ hσR hmono hp hPU het hα hαR (G := 0) (Ideal.zero_mem _)
    (by rw [sub_zero, map_natCast]; exact hpR)
  have hC0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.flatHypothesesOfEtaleHypotheses k Q c (p : k) S z _ hE0
  obtain ⟨hdom0, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.quotientIsDomainWithMonomialValuations k Q (p : k) S z _ hC0
  have hA10 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.quotientMonomialIdealProperties k Q (p : k) S z _ hC0).1 ∅ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.isMonoidIdeal_empty Q)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.monomialIdeal_empty] at hA1 hA10
  have : IsNoetherianRing (Localization.AtPrime z) :=
    IsLocalization.isNoetherianRing z.primeCompl _ hnoeth
  have hmax0 : algebraMap S (Localization.AtPrime z) ((p : S) - 0) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime z) := by
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ z, hz, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.mem_comapMaximalIdeal_iff, sub_zero, map_natCast]
    exact hpR
  have hSzD : IsDomain (Localization.AtPrime z) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.isDomain_of_isDomain_quotient_nonZeroDivisor _ hmax0 (fun y hy => by simpa using hA10 y (by rw [hy]; exact Ideal.zero_mem _)) hdom0
  have hFF0 : algebraMap S (Localization.AtPrime z) ((p : S) - G) ≠ 0 := by
    intro h0
    have := hA1 1 (by rw [h0, zero_mul]; exact Ideal.zero_mem _)
    rw [Ideal.mem_bot] at this
    exact one_ne_zero this
  letI : Algebra k (Localization.AtPrime z) :=
    ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (Localization.AtPrime z)).comp (algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c))).toAlgebra
  haveI : IsScalarTower k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (Localization.AtPrime z) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨hTD, htrP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.isDomain_and_trdeg_toricPolynomialRing_le k Q hQ.1 c
  have halg : Algebra.IsAlgebraic (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (Localization.AtPrime z) := ⟨fun x =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.mem_algebraicClosure_of_isLocalization (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (T := Localization.AtPrime z) (S := S) (S' := Localization.AtPrime z)
      z.primeCompl (RingHom.id _)
      (fun s => hcl (Localization.AtPrime z) (IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (Localization.AtPrime z)) s) x⟩
  haveI := het
  have : Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S := inferInstance
  have : Module.Flat S (Localization.AtPrime z) := IsLocalization.flat _ z.primeCompl
  have : Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (Localization.AtPrime z) := Module.Flat.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S _
  have hinj : Function.Injective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (Localization.AtPrime z)) := by
    rw [RingHom.injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Localization.AtPrime z)
      (mem_nonZeroDivisors_of_ne_zero hne)
    have : a • (1 : Localization.AtPrime z) = a • 0 := by rw [Algebra.smul_def, ha, zero_mul, smul_zero]
    exact one_ne_zero (hreg this)
  have : Nontrivial k := (algebraMap k K).domain_nontrivial
  have : FaithfulSMul k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.algebraMap_addMonoidAlgebra_injective k Q ?_
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply] at h
    exact MvPolynomial.C_injective _ _ h
  have : FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (Localization.AtPrime z) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have e := trdeg_add_eq k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (A := Localization.AtPrime z)
  rw [trdeg_eq_zero (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (A := Localization.AtPrime z), add_zero] at e
  have hle : Algebra.trdeg k (Localization.AtPrime z) ≤ ((m + 1 : ℕ) : Cardinal) := by rw [← e, ← hrc]; exact htrP
  have hdep := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.not_algebraicIndependent_of_trdeg_le hle
  set I := Ideal.span {algebraMap S (Localization.AtPrime z) ((p : S) - G)} with hI
  have hdepD : ∀ g : Fin (m + 1) → (Localization.AtPrime z ⧸ I), ¬ AlgebraicIndependent k g := fun g =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.not_algebraicIndependent_of_map_eq_zero (Ideal.Quotient.mkₐ k I) hdep hFF0
      (by rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl) g
      (fun i => Ideal.Quotient.mkₐ_surjective k I (g i))
  have hdomD : IsDomain (Localization.AtPrime z ⧸ I) := hdom
  let ψA : (Localization.AtPrime z ⧸ I) →ₐ[k] K :=
    { _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.quotientLift σ hσR _ hpG with
      commutes' := fun a => by
        show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.quotientLift σ hσR _ hpG (Ideal.Quotient.mk I (algebraMap k _ a)) = _
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.quotientLift_mk]
        show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.localizationLift σ hσR (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (Localization.AtPrime z) (algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) a)) = _
        rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (Localization.AtPrime z), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.localizationLift_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.algebraMap_eq_toricConst, hconst] }
  have hψ : ∀ y : S, ψA (Ideal.Quotient.mk I (algebraMap S _ y)) = σ y := fun y => by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.quotientLift σ hσR _ hpG (Ideal.Quotient.mk I _) = _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.quotientLift_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.localizationLift_algebraMap]
  obtain ⟨g, hgi, hgA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.exists_algebraicIndependent_mem_of_trdeg_eq A hfrac htr
  intro x hx
  have ho : Ideal.Quotient.mk I (algebraMap S _ x) = 0 := by
    by_contra ho
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.not_algebraicIndependent_of_map_eq_zero ψA hdepD ho (by rw [hψ, hx]) g (fun i => ?_) hgi
    obtain ⟨y, hy⟩ := hA (g i) (hgA i)
    exact ⟨Ideal.Quotient.mk I (algebraMap S _ y), by rw [hψ, hy]⟩
  rw [Ideal.Quotient.eq_zero_iff_mem, hI, ← Set.image_singleton, ← Ideal.map_span] at ho
  obtain ⟨⟨⟨a, ha⟩, t⟩, hat⟩ :=
    (IsLocalization.mem_map_algebraMap_iff z.primeCompl (Localization.AtPrime z)).1 ho
  rw [← map_mul] at hat
  obtain ⟨c', hc⟩ := (IsLocalization.eq_iff_exists z.primeCompl (Localization.AtPrime z)).1 hat
  refine ⟨c' * t, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.not_mem_comapMaximalIdeal_iff σ hσR _).1 (z.primeCompl.mul_mem c'.2 t.2), ?_⟩
  have e' : (c' : S) * t * x = c' * a := by rw [← hc]; ring
  rw [e']; exact Ideal.mul_mem_left _ _ ha

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.KernelAndMonomialIdeals
