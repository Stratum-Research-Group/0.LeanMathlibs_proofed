import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatSpreadOfLogRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LocalToricLift
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LocalizedQuotientPresentation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogCoordinateNeighborhood

universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def LocalFlatToricReductionExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A R : Subalgebra Λ K) (πR : Set K),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → R ∈ spec A → ∀ (C : LogCoordinates R πR) (α : Fin C.r → ℤ) (hα : α ∈ C.Q),
    unitMonomial C.e α ∈ nonUnitsIn R → (p : K) ∈ spanIn R {unitMonomial C.e α} → (∀ i, algebraMap Λ K (t i) ∈ spanIn R {unitMonomial C.e α}) →
    ∃ s ∈ A, IsUnitIn R s ∧ ∃ (hem : ∀ q ∈ C.Q, unitMonomial C.e q ∈ away A s) (hyA : ∀ i, C.y i ∈ away A s)
      (Rb : Type u) (_ : CommRing Rb) (_ : Algebra (AddMonoidAlgebra κ C.Q) Rb),
      Algebra.FiniteType (AddMonoidAlgebra κ C.Q) Rb ∧ Module.Flat (AddMonoidAlgebra κ C.Q) Rb ∧
      ∃ θ : Rb →+* away A s ⧸ Ideal.span {(⟨unitMonomial C.e α, hem α hα⟩ : away A s)},
        Function.Surjective θ ∧
        RingHom.ker θ = Ideal.span {algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single ⟨α, hα⟩ 1)} ∧
        (∀ q : C.Q, θ (algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single q 1)) =
          Ideal.Quotient.mk _ ⟨unitMonomial C.e q, hem q q.2⟩) ∧
        (∀ a : Λ, θ (algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single 0 (red a))) =
          algebraMap Λ (away A s ⧸ Ideal.span {(⟨unitMonomial C.e α, hem α hα⟩ : away A s)}) a) ∧
        ∃ (z : Ideal Rb) (_ : z.IsPrime) (y' : Fin C.c → Rb),
          (∀ (x : Rb) (b : away A s), θ x = Ideal.Quotient.mk _ b → (x ∈ z ↔ (b : K) ∈ nonUnitsIn R)) ∧
          (∀ i, θ (y' i) = Ideal.Quotient.mk _ ⟨C.y i, hyA i⟩) ∧
          IsRegularLocalRing (Localization.AtPrime z ⧸
            (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := C.Q) κ Rb)).map (algebraMap Rb (Localization.AtPrime z))) ∧
          ringKrullDim (Localization.AtPrime z ⧸
            (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := C.Q) κ Rb)).map (algebraMap Rb (Localization.AtPrime z))) =
            ((C.c : ℕ∞) : WithBot ℕ∞) ∧
          maximalIdeal (Localization.AtPrime z) =
            (FlatRelativelyPerfectRecognition.nonzeroChartIdeal (FlatRelativelyPerfectRecognition.monomialChar (Q := C.Q) κ Rb)).map (algebraMap Rb (Localization.AtPrime z)) ⊔
              Ideal.span (Set.range fun i => algebraMap Rb (Localization.AtPrime z) (y' i))

end

set_option maxHeartbeats 1600000 in
theorem localFlatToricReductionExists (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : LocalFlatToricReductionExists Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ A R πR hA hR C α hα hnu hp ht
  have := hB.noeth
  obtain ⟨hL, hloc⟩ := NormalAffineChart.mem_spec_iff.1 hR
  have := AwayLocalization.isLocalRing_of_isLocalSubalgebra hL
  have : IsNoetherianRing R := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint ⟨A, hA, hR⟩).2.2.2.1
  obtain ⟨s, hs, hu, hem, hyA, hc⟩ := exists_away_containing_logCoordinates hloc C (unitMonomial C.e α) (ι := Option (Fin m))
    (fun o => algebraMap Λ K (o.elim (p : Λ) t)) (by
      rintro (_ | i)
      · simpa using hp
      · exact ht i)
  have hsR : away A s ≤ R := AwayLocalization.away_le hloc.1 hu.2.2
  have he := hem α hα
  have hker : RingHom.ker red ≤ RingHom.ker (algebraMap Λ (away A s ⧸ Ideal.span {(⟨unitMonomial C.e α, he⟩ : away A s)})) := by
    have k : ∀ o : Option (Fin m), o.elim (p : Λ) t ∈
        RingHom.ker (algebraMap Λ (away A s ⧸ Ideal.span {(⟨unitMonomial C.e α, he⟩ : away A s)})) := fun o => by
      obtain ⟨c, hc1, hc2⟩ := hc o
      rw [RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton'.2 ⟨⟨c, hc1⟩, Subtype.ext hc2.symm⟩
    rw [hB.red_ker, hB.maxl, Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [k none, k (some i)]
  let fκ := residueLiftOfKerLe red hB.red_surj _ hker
  let χ1 : Multiplicative C.Q →* away A s ⧸ Ideal.span {(⟨unitMonomial C.e α, he⟩ : away A s)} :=
    (Ideal.Quotient.mk _).toMonoidHom.comp (unitMonomialHom C.e C.Q (away A s) hem)
  obtain ⟨n, ψ, hψ, hψC⟩ := exists_surjective_mvPolynomial_away_quotient C.Q A hA.1 he red fκ (residueLiftOfKerLe_apply red hB.red_surj _ hker) χ1
  have hψs : ∀ (q : C.Q) (a : κ), ψ (algebraMap (AddMonoidAlgebra κ C.Q) _ (AddMonoidAlgebra.single q a)) =
      fκ a * Ideal.Quotient.mk _ ⟨unitMonomial C.e q, hem q q.2⟩ := fun q a => by
    rw [hψC]; exact AddMonoidAlgebra.liftNC_single _ _ _ _
  let χ := unitMonomialHom C.e C.Q R C.mem
  let α' : C.Q := ⟨α, hα⟩
  have hα0 : α' ≠ 0 := fun h => by
    have h0 : α = 0 := congrArg Subtype.val h
    rw [h0, unitMonomial_zero] at hnu
    exact hnu.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have hJ : Ideal.span {χ (Multiplicative.ofAdd α')} ≤ maximalIdeal R :=
    (Ideal.span_singleton_le_iff_mem _).2 (LogRegularWeightFiltration.mem_maximalIdeal_of_mem_nonUnitsIn hnu)
  have : Nontrivial (R ⧸ Ideal.span {χ (Multiplicative.ofAdd α')}) :=
    Ideal.Quotient.nontrivial_iff.2 fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hJ))
  have : IsLocalRing (R ⧸ Ideal.span {χ (Multiplicative.ofAdd α')}) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have haa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ = nonUnitMonomialIdeal R C.e C.Q := nonzeroMonomialIdeal_unitMonomialHom C
  have hreg : IsRegularLocalRing (R ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ) := by rw [haa]; exact LogRegularWeightFiltration.isRegularLocalRing_quotient_nonUnitMonomialIdeal C
  have hdq : ringKrullDim (R ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ) = ((C.c : ℕ∞) : WithBot ℕ∞) := by rw [haa]; exact C.dimq
  let ι : (away A s ⧸ Ideal.span {(⟨unitMonomial C.e α, he⟩ : away A s)}) →+* R ⧸ Ideal.span {χ (Multiplicative.ofAdd α')} :=
    quotientInclusionOfLe hsR he
  have hl1 : ∀ a, ∃ x y, IsUnit (ι y) ∧ a * ι y = ι x := exists_isUnit_mul_quotientInclusionOfLe_eq hloc hsR he
  have hl2 : ∀ x, ι x = 0 → ∃ w, IsUnit (ι w) ∧ w * x = 0 := exists_isUnit_mul_eq_zero_of_quotientInclusionOfLe_eq_zero hloc hsR he
  obtain ⟨u0, hu0, H⟩ := exists_flat_finiteType_surjection_ker_eq_span FlatnessAndRegularity.krullDim_associatedGraded_eq FlatnessAndRegularity.flatQuotientOfWeaklyRegularClosedFiber flatLocus_isOpen κ R C.Q χ α' ⟨C.fg, C.sat, C.gen⟩ (isSharp_monoid C)
    hα0 (haa ▸ LogRegularWeightFiltration.nonUnitMonomialIdeal_le_maximalIdeal C) hreg (by rw [hdq, C.dim]; push_cast; rfl)
    (ι.comp (ψ.comp (algebraMap _ _))) (fun q => by
      change ι (ψ (algebraMap _ _ (AddMonoidAlgebra.single (Multiplicative.toAdd q) (1 : κ)))) = _
      rw [hψs, map_one, one_mul]; rfl)
    _ ψ hψ ι (fun _ => rfl) (by
      rw [hψs, map_one, one_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)) hl1 hl2
  obtain ⟨β, hβ⟩ := Ideal.Quotient.mk_surjective (ψ u0)
  have hβu : IsUnitIn R (β : K) := by
    rw [← hβ] at hu0
    exact (NormalAffineChart.isUnitIn_iff_isUnit (Subalgebra.inclusion hsR β)).2 (isUnit_of_isUnit_quotient_mk hJ hu0)
  obtain ⟨N, hb⟩ := (AwayLocalization.mem_away_iff hs hu.2.1).1 β.2
  have hbu : IsUnitIn R (s ^ N * β) := AwayLocalization.isUnitIn_mul (AwayLocalization.isUnitIn_pow hu N) hβu
  have hsb := AwayLocalization.isUnitIn_mul hu hbu
  obtain ⟨v1, hv1⟩ := hψ (Ideal.Quotient.mk _ (⟨s, AwayLocalization.le_away A s hs⟩ ^ N))
  have hle := away_le_away_mul (A := A) hb hsb.2.1
  have hsR2 : away A (s * (s ^ N * β)) ≤ R := AwayLocalization.away_le hloc.1 hsb.2.2
  letI := (awayQuotientMapOfLe A hle he).toAlgebra
  have hAw := isLocalization_away_awayQuotientMapOfLe A hs hb hsb.2.1 he
  have e1 : ψ (u0 * v1) = Ideal.Quotient.mk _ ⟨s ^ N * β, AwayLocalization.le_away A s hb⟩ := by
    rw [map_mul, hv1, ← hβ, ← map_mul]; congr 1; exact Subtype.ext (by simp [mul_comm])
  have hAw' := hAw
  rw [← e1] at hAw'
  obtain ⟨Rb, _, _, hft, hfl, θ, hθ, hk, hθk⟩ := H v1 (by
    rw [hv1, map_pow, map_pow]
    exact (((NormalAffineChart.isUnitIn_iff_isUnit (⟨s, hu.1⟩ : R)).1 hu).map (Ideal.Quotient.mk _)).pow N)
    (away A (s * (s ^ N * β)) ⧸ Ideal.span {(⟨unitMonomial C.e α, hle he⟩ : away A (s * (s ^ N * β)))})
  let ι2 : (away A (s * (s ^ N * β)) ⧸ Ideal.span {(⟨unitMonomial C.e α, hle he⟩ : away A (s * (s ^ N * β)))}) →+*
      R ⧸ Ideal.span {χ (Multiplicative.ofAdd α')} := quotientInclusionOfLe hsR2 (hle he)
  have hι : ι2.comp (algebraMap _ _) = ι := RingHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  obtain ⟨hp1, hp2⟩ := exists_fraction_and_mul_mem_ker_comp_of_surjective (Submonoid.powers (ψ (u0 * v1))) ι ι2 hι hl1 hl2 θ hθ _ hk
  have hθq : ∀ q : C.Q, θ (algebraMap (AddMonoidAlgebra κ C.Q) Rb (AddMonoidAlgebra.single q 1)) =
      Ideal.Quotient.mk _ ⟨unitMonomial C.e q, hle (hem q q.2)⟩ := fun q => by
    rw [hθk, hψs, map_one, one_mul]; rfl
  choose y' hy' using fun i => hθ (Ideal.Quotient.mk _ ⟨C.y i, hle (hyA i)⟩)
  have hz := isRegularLocalRing_localization_quotient_nonzeroChartIdeal χ α' hα0 Rb (ι2.comp θ) hp1 hp2 (fun q => by rw [RingHom.comp_apply, hθq]; rfl) hreg hdq (LogRegularWeightFiltration.parametersInRing C)
    (by rw [haa]; exact le_antisymm (LogRegularWeightFiltration.maximalIdeal_le_nonUnitMonomialIdeal_sup_span C) (sup_le (LogRegularWeightFiltration.nonUnitMonomialIdeal_le_maximalIdeal C)
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact LogRegularWeightFiltration.parametersInRing_mem_maximalIdeal C i))))
    y' (fun i => by rw [RingHom.comp_apply, hy']; rfl)
  refine ⟨s * (s ^ N * β), mul_mem hs hb, hsb, fun q hq => hle (hem q hq), fun i => hle (hyA i), Rb, _, _, hft, hfl, θ, hθ,
    hk, hθq, fun a => ?_, _, inferInstance, y', fun x b hxb => ?_, hy', hz⟩
  · rw [hθk, hψs, residueLiftOfKerLe_apply]
    have : (⟨unitMonomial C.e (0 : C.Q), hem _ (0 : C.Q).2⟩ : away A s) = 1 := Subtype.ext (unitMonomial_zero _)
    rw [this, map_one, mul_one]; rfl
  · rw [Ideal.mem_comap, RingHom.comp_apply, hxb, mem_maximalIdeal, mem_nonunits_iff]
    have hi := NormalAffineChart.isUnitIn_iff_isUnit (Subalgebra.inclusion hsR2 b)
    exact ⟨fun h => ⟨hsR2 b.2, fun hb => h ((hi.1 hb).map (Ideal.Quotient.mk _))⟩,
      fun h hb => h.2 (hi.2 (isUnit_of_isUnit_quotient_mk hJ hb))⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LocalToricLift
