import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicClosure
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.AlgebraicIndependence
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.KernelAndMonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwaySubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ComapMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAwayRange
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAwayRangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadicalIn
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricPolynomialRingNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalChartOfLocalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.ChartAtUnramifiedPoint
section
universe u

variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.range_val_eq_away_one (A : Subalgebra k K) : Set.range (A.val : A →+* K) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A 1 : Set K) := by
  ext x
  rw [SetLike.mem_coe, (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k).mem_away A.one_mem one_ne_zero]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨0, by simpa using a.2⟩
  · rintro ⟨n, hn⟩
    exact ⟨⟨x, by simpa using hn⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.exists_toroidalChart_of_unramifiedAt [IsDomain k] [CharZero k] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (A : Subalgebra k K) (P : Ideal A) [P.IsPrime] (p : ℕ)
    {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) (y : Fin c → K)
    (hp : p.Prime) (hPU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p) (hAfg : A.FG) (hfrac : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q) (hαint : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q α)
    (hπR : π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) (hαR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P))
    (hpπ : (p : K) ∈ π (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P)) (htr : ((r + c : ℕ) : Cardinal.{u}) = Algebra.trdeg k K + 1)
    (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c →+* A) (hconst : ∀ a : k, Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q c a) = algebraMap k A a)
    (hmono : ∀ q : Q, (Φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q) : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q : Fin r → ℤ))
    (hy : ∀ i, (Φ (MvPolynomial.X i) : K) = y i)
    (hunr : @Algebra.IsUnramifiedAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) A _ _ Φ.toAlgebra P _) :
    ∃ s ∈ A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) s ∧ ∃ (S : Type u) (_ : CommRing S) (_ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S),
      Algebra.Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S ∧ IsNoetherianRing S ∧ ∃ (σ : S →+* K) (G : S),
      Set.range σ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A s : Set K) ∧
      (∀ a : k, σ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricConst k Q c a)) = algebraMap k K a) ∧
      (∀ q : Q, σ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q : Fin r → ℤ)) ∧
      (∀ i, σ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (MvPolynomial.X i)) = y i) ∧
      G ∈ Ideal.span {x : S | ∃ q : Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q (q : Fin r → ℤ) ∧
        x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c q)} ∧
      σ ((p : S) - G) = 0 ∧
      ∀ x : S, σ x = 0 → ∃ t : S, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (σ t) ∧ t * x ∈ Ideal.span {(p : S) - G} := by
  set R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P with hRdef
  have hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := ⟨P, inferInstance, rfl⟩
  have hspec := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k).spec_iff.1 hR
  haveI : IsLocalRing R := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k).loc_iff.1 hspec.1
  have hAR : A ≤ R := hspec.2.1
  obtain ⟨m, hrc, htrm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.exists_nat_of_natCast_eq_add_one htr
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) A := Φ.toAlgebra
  have hΦ : ∀ t, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) A t = Φ t := fun _ => rfl
  haveI : IsScalarTower k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) A := IsScalarTower.of_algebraMap_eq fun a => by
    rw [hΦ, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.algebraMap_eq_toricConst, hconst]
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  haveI : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) A
  haveI := hunr
  obtain ⟨f, hfP, Pe, φ, hφ⟩ :=
    Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) P
  have hfR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (f : K) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff inferInstance f).2 hfP
  obtain ⟨σ₀, hσ₀, -, m₀, -, hr₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_localization_away_range_eq (A.val : A →+* K) A.one_mem one_ne_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.range_val_eq_away_one A) f hfR.2.1
  simp only [one_pow, one_mul] at hr₀
  change Set.range σ₀ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (f : K) : Set K) at hr₀
  set σ₁ : Pe.Ring →+* K := σ₀.comp φ.toRingHom with hσ₁def
  have hr₁ : Set.range σ₁ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A (f : K) : Set K) := by
    rw [← hr₀]
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨φ w, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := hφ w
      exact ⟨v, rfl⟩
  have hσ₁ : ∀ t, σ₁ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) Pe.Ring t) = (Φ t : K) := fun t => by
    show σ₀ (φ (algebraMap _ _ t)) = _
    rw [φ.commutes, IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) A (Localization.Away f), hσ₀]
    rfl
  have hpR' : (p : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α} := hπR ▸ hpπ
  obtain ⟨g, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.mem_spanIn_singleton_iff.1 hpR'
  obtain ⟨u, huA, huR, hgu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_isUnitIn_mem_away hR g.2
  have huσ : u ∈ Set.range σ₁ := by
    rw [hr₁]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.le_away A (f : K) huA
  obtain ⟨T₁, hT₁⟩ := huσ
  obtain ⟨σ₂, hσ₂, -, m₁, hm₁, hr₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_localization_away_range_eq σ₁ f.2 hfR.2.1 hr₁ T₁ (by rw [hT₁]; exact huR.2.1)
  rw [hT₁] at hm₁ hr₂
  have hsA : (f : K) * ((f : K) ^ m₁ * u) ∈ A := A.mul_mem f.2 hm₁
  have hsR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((f : K) * ((f : K) ^ m₁ * u)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.isUnitIn_mul hfR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.isUnitIn_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.isUnitIn_pow hfR m₁) huR)
  have hgs : (g : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A ((f : K) * ((f : K) ^ m₁ * u)) := by
    have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.away_le_away_mul (A := A) (b := u) (c := (f : K) ^ (m₁ + 1)) (A.pow_mem f.2 _)
      (mul_ne_zero huR.2.1 (pow_ne_zero _ hfR.2.1))
    have e1 : u * (f : K) ^ (m₁ + 1) = (f : K) * ((f : K) ^ m₁ * u) := by ring
    rw [e1] at hle
    exact hle hgu
  obtain ⟨g', hg'⟩ : (g : K) ∈ Set.range σ₂ := by
    rw [hr₂]
    exact hgs
  obtain ⟨hTD, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.isDomain_and_trdeg_toricPolynomialRing_le k Q hQ.1 c
  haveI : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim.isNoetherianRing_toricPolynomialRing k Q c hQ.1
  haveI : IsNoetherianRing Pe.Ring := Algebra.FiniteType.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) Pe.Ring
  have hnoeth : IsNoetherianRing (Localization.Away T₁) :=
    IsLocalization.isNoetherianRing (Submonoid.powers T₁) _ inferInstance
  have het : Algebra.Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (Localization.Away T₁) := inferInstance
  have hσ₂t : ∀ t, σ₂ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (Localization.Away T₁) t) = (Φ t : K) := fun t => by
    rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) Pe.Ring (Localization.Away T₁), hσ₂, hσ₁]
  set χα := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (Localization.Away T₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial k Q c ⟨α, hαint.1⟩) with hχα
  have hp0 : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K) p]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k K)).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hpG : σ₂ ((p : Localization.Away T₁) - χα * g') = 0 := by
    rw [map_sub, map_natCast, map_mul, hχα, hσ₂t, hmono, hg', ← hg]
    ring
  have hσR : ∀ x, σ₂ x ∈ R := fun x =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.away_le_of_isUnitIn hAR hsR (by rw [← SetLike.mem_coe, ← hr₂]; exact ⟨x, rfl⟩)
  have hA' : ∀ a ∈ A, ∃ x, σ₂ x = a := fun a ha => by
    have : a ∈ Set.range σ₂ := by
      rw [hr₂]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.le_away A _ ha
    exact this
  have hpR : (p : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R := by
    have hg0 : (g : K) ≠ 0 := fun h0 => hp0 (by rw [← hg, h0, zero_mul])
    refine ⟨by rw [← map_natCast (algebraMap k K)]; exact R.algebraMap_mem _, fun hu => hαR.2 ⟨hαR.1, ?_, ?_⟩⟩
    · exact Units.ne_zero _
    · have e2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α)⁻¹ = (g : K) * (p : K)⁻¹ := by
        rw [← hg]
        field_simp [hg0, Units.ne_zero]
      rw [e2]
      exact R.mul_mem g.2 hu.2.2
  have hcl : ∀ (T : Type u) [CommRing T] [IsDomain T] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) T]
      (fa : Localization.Away T₁ →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c] T) (x : Localization.Away T₁), IsAlgebraic (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (fa x) :=
    fun T _ _ _ fa x => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.mem_algebraicClosure_of_isLocalization (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) (T := T) (S := Pe.Ring) (S' := Localization.Away T₁)
      (Submonoid.powers T₁) fa.toRingHom
      (fun s0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.mem_algebraicClosure_of_standardEtalePair Pe (fa.comp (IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q c) Pe.Ring (Localization.Away T₁))) s0) x
  have hker := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.ker_eq_of_trdeg_eq_add_one (R := R) (A := A) hfrac htrm hrc hQ hnoeth het hcl σ₂ hσR hA'
    (fun a => by rw [hσ₂t, hconst]; rfl) (fun q => by rw [hσ₂t, hmono]) hp hPU hαint.1 hαR hpR
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) hpG
  refine ⟨_, hsA, hsR, Localization.Away T₁, inferInstance, inferInstance, het, hnoeth, σ₂, χα * g', hr₂,
    fun a => by rw [hσ₂t, hconst]; rfl, fun q => by rw [hσ₂t, hmono], fun i => by rw [hσ₂t, hy],
    Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨α, hαint.1⟩, hαint, rfl⟩), hpG, hker⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedCriterion.ChartAtUnramifiedPoint
