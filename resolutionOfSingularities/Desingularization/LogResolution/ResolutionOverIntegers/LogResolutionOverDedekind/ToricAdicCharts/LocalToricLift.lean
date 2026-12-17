import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.LocalFlatToricReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogCoordinatesToricPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricLiftOfFlatRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdicCompletionRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FiberwiseFlatness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FormallyEtaleModNilpotent
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LocalToricLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPairFromLogCoordinates

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def LocalToricLiftExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A R : Subalgebra Λ K) (πR : Set K),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A → ∀ (C : LogCoordinates R πR) (α : Fin C.r → ℤ) (hα : α ∈ C.Q),
    unitMonomial C.e α ∈ nonUnitsIn R → (p : K) ∈ spanIn R {unitMonomial C.e α} → (∀ i, algebraMap Λ K (t i) ∈ spanIn R {unitMonomial C.e α}) →
    ∃ s ∈ A, IsUnitIn R s ∧ ∃ (hem : ∀ q ∈ C.Q, unitMonomial C.e q ∈ away A s) (c : ℕ) (y : Fin c → K) (hy : ∀ i, y i ∈ away A s),
      (∀ i, ∃ j, y j = C.y i) ∧
      ∃ (S : Type u) (_ : CommRing S) (T0 : ToricFPair p C.Q c S),
        IsAdicComplete (Ideal.span {(p : S), T0.χ (Multiplicative.ofAdd ⟨α, hα⟩)}) S ∧
        ∃ ψ0 : S →+* away A s ⧸ Ideal.span {(⟨unitMonomial C.e α, hem α hα⟩ : away A s)},
          Function.Surjective ψ0 ∧
          RingHom.ker ψ0 ≤ Ideal.span {(p : S), T0.χ (Multiplicative.ofAdd ⟨α, hα⟩)} ∧
          (∀ q : C.Q, ψ0 (T0.χ (Multiplicative.ofAdd q)) = Ideal.Quotient.mk _ ⟨unitMonomial C.e q, hem q q.2⟩) ∧
          ∀ i, ψ0 (T0.y i) = Ideal.Quotient.mk _ ⟨y i, hy i⟩

theorem localToricLiftExists_of_localFlatToricReductionExists (hSp : LocalFlatToricReductionExists Λ) (hFF : FlatOfFlatOverBaseAndClosedFiber.{0, 0, u})
    (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p) (hCR : ∀ (p : ℕ) [Fact p.Prime], AdicCompletionIsRelativelyPerfect.{u} p)
    (hFN : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u}) : LocalToricLiftExists Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ A R πR hA hR C α hα heN hp ht
  haveI : IsNoetherianRing Λ := hB.noeth
  obtain ⟨s, hsA, hsR, hem, hyA, Rb, _, _, hft, hfl, θ, hθs, hθk, hθχ, -, z, _, y', hz, hθy', hreg, hdim, hrsop⟩ :=
    hSp p κ red ee m sb t ph hB K A R πR hA hR C α hα heN hp ht
  haveI : Nontrivial Rb := nontrivial_of_isPrime z
  haveI : CharP Rb p := charP_of_algebra_monoidAlgebra p κ (M := C.Q) Rb
  haveI : CharP (ResidueField (Localization.AtPrime z)) p :=
    charP_of_injective_ringHom (f := (residue (Localization.AtPrime z)).comp ((algebraMap Rb (Localization.AtPrime z)).comp
      ((algebraMap (AddMonoidAlgebra κ C.Q) Rb).comp (algebraMap κ (AddMonoidAlgebra κ C.Q))))) (RingHom.injective _) p
  haveI : AddMonoid.FG C.Q := (AddMonoid.fg_iff_addSubmonoid_fg C.Q).mpr C.fg
  have hffK : (frobenius κ p).Finite := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.FrobeniusFiniteIntegralClosure.isFrobeniusFinite_of_isPBasis p hB.pbasis
  have hfκQ : (algebraMap κ (AddMonoidAlgebra κ C.Q)).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have hRbF : (frobenius Rb p).Finite :=
    FlatRelativelyPerfectRecognition.frobenius_finite_of_finiteType ((algebraMap _ Rb).comp (algebraMap κ (AddMonoidAlgebra κ C.Q)))
      ((RingHom.finiteType_algebraMap.mpr hft).comp hfκQ) hffK
  obtain ⟨c'', b, hb⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization.exists_isPBasis_residueField p hRbF z (Localization.AtPrime z)
  obtain ⟨y'', hy''⟩ := exists_isPBasis_residue_lift p z b hb
  have hchi : ∀ q : C.Q, q ≠ 0 → FlatRelativelyPerfectRecognition.monomialChar (Q := C.Q) κ Rb (Multiplicative.ofAdd q) ∈ z := by
    intro q hq0
    have e1 : FlatRelativelyPerfectRecognition.monomialChar (Q := C.Q) κ Rb (Multiplicative.ofAdd q) =
        algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single q 1) := rfl
    rw [e1, hz _ _ (hθχ q)]
    exact unitMonomial_mem_nonUnitsIn_of_ne_zero C q.2 (fun h0 => hq0 (Subtype.ext h0))
  have H : FlatRelativelyPerfectRecognition.IsToricPBasisChartAt p κ C.Q Rb y' y'' z :=
    ⟨⟨C.fg, C.sat, C.gen⟩, fun a ha ha' => eq_zero_of_mem_of_neg_mem (π := fun _ => πR) C ha ha', hffK, hft, hfl, hchi, hreg, hdim,
      hrsop, hy''⟩
  obtain ⟨h, hhz, hBc, hffB, hflB, hrelB⟩ :=
    FlatRelativelyPerfectRecognition.existsAwayFFiniteFlatRelPerf_of_isToricPBasisChartAt (FlatnessOfRelativelyPerfect.recognitionLemma_of_miracleFlatness (p := p) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.miracleFlatness hFF) κ C.Q Rb y' y'' z H
  set φ : ToricPolynomialRing (ZMod p) C.Q (C.c + c'') →+* Localization.Away h :=
    (algebraMap Rb (Localization.Away h)).comp (FlatRelativelyPerfectRecognition.toricPolynomialLift (p := p) (FlatRelativelyPerfectRecognition.monomialChar (Q := C.Q) κ Rb) (Fin.append y' y'')) with hφ
  letI : Algebra (ToricPolynomialRing (ZMod p) C.Q (C.c + c'')) (Localization.Away h) := φ.toAlgebra
  haveI : CharP (ToricPolynomialRing (ZMod p) C.Q (C.c + c'')) p := ToricRelativeFrobenius.charP_toricPolynomialRing (p := p) C.Q (C.c + c'')
  haveI : CharP (Localization.Away h) p := hBc
  haveI : IsNoetherianRing (AddMonoidAlgebra κ C.Q) := Algebra.FiniteType.isNoetherianRing κ _
  haveI : IsNoetherianRing Rb := Algebra.FiniteType.isNoetherianRing (AddMonoidAlgebra κ C.Q) Rb
  haveI : IsNoetherianRing (Localization.Away h) :=
    IsLocalization.isNoetherianRing (Submonoid.powers h) _ inferInstance
  obtain ⟨S0, _, T0, ψ, hψχ, hψy⟩ :=
    exists_toricFPair_of_isRelativelyPerfect (hFL p) C.Q (C.c + c'') ⟨C.fg, C.sat, C.gen⟩ (Localization.Away h) hffB hflB hrelB
  have hψχ' : ∀ q : C.Q, ψ (Ideal.Quotient.mk _ (T0.χ (Multiplicative.ofAdd q))) =
      algebraMap Rb (Localization.Away h) (algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single q 1)) := by
    intro q
    rw [hψχ q]
    show φ _ = _
    rw [hφ, RingHom.comp_apply, toricPolynomialLift_toricMonomial]
    rfl
  have hψy' : ∀ i, ψ (Ideal.Quotient.mk _ (T0.y i)) = algebraMap Rb (Localization.Away h) (Fin.append y' y'' i) := by
    intro i
    rw [hψy i]
    show φ _ = _
    rw [hφ, RingHom.comp_apply, toricPolynomialLift_X]
  have hAR : A ≤ R := ((chartAxioms_of_isNoetherianRing Λ).spec_iff.1 hR).2.1
  obtain ⟨bh, hbh⟩ := Ideal.Quotient.mk_surjective (θ h)
  have hbhR : IsUnitIn R (bh : K) := by
    have h1 := (hz h bh hbh.symm).not.mp hhz
    by_contra h2
    exact h1 ⟨away_le_of_le_of_isUnitIn hAR hsR bh.2, h2⟩
  obtain ⟨s', hs'A, hs'R, hle, hbinv, hback⟩ := exists_away_le_away_inv_mem hR hsA hsR bh.2 hbhR
  have hj : Ideal.span {(⟨unitMonomial C.e α, hem α hα⟩ : away A s)} ≤
      (Ideal.span {(⟨unitMonomial C.e α, hle (hem α hα)⟩ : away A s')}).comap (Subalgebra.inclusion hle).toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span rfl
  set jq := Ideal.quotientMap (Ideal.span {(⟨unitMonomial C.e α, hle (hem α hα)⟩ : away A s')})
    (Subalgebra.inclusion hle).toRingHom hj with hjqdef
  have hjmk : ∀ u : away A s, jq (Ideal.Quotient.mk _ u) = Ideal.Quotient.mk _ (Subalgebra.inclusion hle u) :=
    fun u => Ideal.quotientMap_mk
  set f : Rb →+* away A s' ⧸ Ideal.span {(⟨unitMonomial C.e α, hle (hem α hα)⟩ : away A s')} := jq.comp θ with hfdef
  have hbunit : IsUnit (Subalgebra.inclusion hle bh) := by
    refine IsUnit.of_mul_eq_one (⟨(bh : K)⁻¹, hbinv⟩ : away A s') (Subtype.ext ?_)
    show (bh : K) * (bh : K)⁻¹ = 1
    exact mul_inv_cancel₀ hbhR.2.1
  have hfh : f h = Ideal.Quotient.mk _ (Subalgebra.inclusion hle bh) := by
    show jq (θ h) = _
    rw [← hbh, hjmk]
  have hu : IsUnit (f h) := hfh ▸ hbunit.map _
  have hsurj : ∀ y, ∃ x : Rb, ∃ N : ℕ, f h ^ N * y = f x := by
    intro y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨N, hN⟩ := hback w w.2
    obtain ⟨x, hx⟩ := hθs (Ideal.Quotient.mk _ (⟨(bh : K) ^ N * w, hN⟩ : away A s))
    refine ⟨x, N, ?_⟩
    show _ = jq (θ x)
    rw [hx, hjmk, hfh, ← map_pow, ← map_mul]
    congr 1
  have hker : ∀ x, f x = 0 → ∃ M : ℕ, h ^ M * x ∈
      Ideal.span {algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single ⟨α, hα⟩ 1)} := by
    intro x hx
    obtain ⟨u, hu'⟩ := Ideal.Quotient.mk_surjective (θ x)
    have h1 : Subalgebra.inclusion hle u ∈ Ideal.span {(⟨unitMonomial C.e α, hle (hem α hα)⟩ : away A s')} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hjmk, hu']
      exact hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨M, hM⟩ := hback c c.2
    refine ⟨M, ?_⟩
    rw [← hθk, RingHom.mem_ker, map_mul, map_pow, ← hbh, ← hu', ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_span_singleton'.mpr ⟨⟨(bh : K) ^ M * c, hM⟩, Subtype.ext ?_⟩
    have hc' : (c : K) * unitMonomial C.e α = u := congrArg Subtype.val hc
    show (bh : K) ^ M * c * unitMonomial C.e α = (bh : K) ^ M * u
    rw [mul_assoc, hc']
  obtain ⟨hψBs, hψBk, hψBc⟩ := away_lift_surjective_and_ker_le_map f h hu _ hsurj hker
  have hfχ : ∀ q : C.Q, f (algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single q 1)) =
      Ideal.Quotient.mk _ (⟨unitMonomial C.e q, hle (hem q q.2)⟩ : away A s') := by
    intro q
    show jq (θ _) = _
    rw [hθχ q, hjmk]
    rfl
  obtain ⟨ψ0, hψ0s, hψ0k, hcompl, hψ0c⟩ := exists_adicCompletion_surjective_lift p ψ (IsLocalization.Away.lift h hu) hψBs
    (T0.χ (Multiplicative.ofAdd ⟨α, hα⟩))
    (by rw [hψχ', hψBc, hfχ]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
    (fun w hw => by
      have := hψBk w hw
      rwa [Ideal.map_span, Set.image_singleton, ← hψχ'] at this)
  obtain ⟨T', hT'χ, hT'y⟩ := exists_toricFPair_adicCompletion_localizationAway Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.adicCompletionNoetherian (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect p) (hCR p) hFN T0 (1 : S0)
    (Ideal.span {(p : Localization.Away (1 : S0)), algebraMap S0 _ (T0.χ (Multiplicative.ofAdd ⟨α, hα⟩))})
    (Ideal.subset_span (Set.mem_insert _ _))
  choose yb hyb using fun j : Fin c'' => Ideal.Quotient.mk_surjective (θ (y'' j))
  have hyy : ∀ i, Fin.append (fun i => C.y i) (fun j => (yb j : K)) i ∈ away A s' := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hle (hyA i)
    · rw [Fin.append_right]; exact hle (yb j).2
  refine ⟨s', hs'A, hs'R, fun q hq => hle (hem q hq), C.c + c'', Fin.append (fun i => C.y i) (fun j => (yb j : K)), hyy,
    fun i => ⟨Fin.castAdd c'' i, Fin.append_left _ _ i⟩, _, inferInstance, T', ?_, ψ0, hψ0s, ?_, ?_, ?_⟩
  · rw [hT'χ]; exact hcompl
  · rw [hT'χ]; exact hψ0k
  · intro q
    rw [hT'χ, hψ0c, hψχ', hψBc]
    exact hfχ q
  · intro i
    rw [hT'y, hψ0c, hψy', hψBc]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      show jq (θ (y' i)) = _
      rw [hθy', hjmk]
      congr 1
      apply Subtype.ext
      simp
    · rw [Fin.append_right]
      show jq (θ (y'' j)) = _
      rw [← hyb, hjmk]
      congr 1
      apply Subtype.ext
      simp

theorem localToricLiftExists : LocalToricLiftExists Λ :=
  localToricLiftExists_of_localFlatToricReductionExists Λ (localFlatToricReductionExists Λ) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatOverBaseAndFiber.{0, 0, u} (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricLiftRelativelyPerfect.existsToricLiftOfFlatRelativelyPerfect.{u} p)
    (fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u} p) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u}

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LocalToricLift
