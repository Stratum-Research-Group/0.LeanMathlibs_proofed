import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.WittVectorCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.SeminormPoints
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
variable {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}

theorem exists_liesOnChart_of_definingEquation_eq_zero (hAC : MonicPolynomialsHaveRoots V) (C : StrictLogChart p n S) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (η : S →+* UntiltRing V ξ)
    (hFF : η (C.definingEquation p) = 0) (hne : η C.monomial ≠ 0) (hlt : untiltRingNorm V ξ (η C.monomial) < 1) :
    ∃ j, LiesOnChart V C j ∧ (∀ s, Ideal.Quotient.mk _ (j s) = η s) ∧ Ideal.span {j (C.definingEquation p)} = Ideal.span {ξ} := by
  obtain ⟨j, τ₀, h1, h2, h3⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V n S hAC C ξ η hξ hFF (fun i hi h0 => hne (by
    show η (∏ l, C.coord l ^ C.α l) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_pow, h0, zero_pow (by have := C.α_pos i hi; omega)]))) hlt
  exact ⟨j, ⟨τ₀, h1⟩, h2, h3⟩

variable {κ k K : Type u} [Field κ] [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {sd : DoubleChartSide p C κ k K}
  {Rs : Subalgebra k K} (sc : LogLiftChart sd Rs)

theorem LogLiftChart.exists_liesOnChart_liesOver_of_isCenter (hAC : MonicPolynomialsHaveRoots V) {j : S →+* WittVector p O} {R' : Subalgebra k K} (hj : LiesOnChart V C j)
    (h : sd.IsCenter V j R') (hR' : R' ∈ spec sc.A') : ∃ j', LiesOnChart V sc.C' j' ∧ LiesOver C sc.C' sc.L.Φ j' j := by
  have hξ := hj.isDistinguished_definingEquation_wittVector
  obtain ⟨η', hη'⟩ := (doubleChartSide_hasCenters V sd).ext j R' hj h
  have hA := (sd.b0.base.spec_iff.1 hR').2.1
  let η₁ : sc.A' →+* UntiltRing V (j (C.definingEquation p)) := η'.comp (Subalgebra.inclusion hA).toRingHom
  have h₁ : ∀ (a : sd.R) (s : S), Ideal.Quotient.mk _ s = sd.fch.ι a →
      η₁ (Subalgebra.inclusion sc.le a) = Ideal.Quotient.mk _ (j s) := fun a s hs => hη' a (hA (sc.le a.2)) s hs
  obtain ⟨-, -, -, hle, -, -, -, -, hex, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  obtain ⟨c, hc⟩ := hex (j C.monomial)
  have hc0 : c ≠ 0 := fun h0 => hj.normAt_monomial_ne_zero_wittVector (by rw [normAt, hc, h0, map_zero])
  have hc1 : V.v c < 1 := hc ▸ hj.normAt_monomial_lt_one_wittVector
  set J := Ideal.span {Ideal.Quotient.mk (Ideal.span {j (C.definingEquation p)}) (WittVector.teichmuller p c)}
  have hx : Ideal.Quotient.mk (Ideal.span {j (C.definingEquation p)}) (j C.monomial) ∈ J := by
    obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 ((hle _ c).1 hc.le)
    rw [← e, map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), mul_zero, add_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨η, hFF, hη⟩ := exists_extend_to_chartRing_of_isAdicComplete V sc.C' _ sc.familyProperties hξ η₁ c hc0 hc1 fun r hr => by
    rw [← sc.pi] at hr
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [map_mul, h₁ _ _ sd.hπ.symm]; exact Ideal.mul_mem_left _ _ hx
  have : IsAdicComplete J (UntiltRing V (j (C.definingEquation p))) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction.untiltRing_isAdicComplete V (ChartDistanceProperties.untiltNormIsValuation V) (wittIsAdicComplete V) hξ c hc0 hc1
  have haus : ∀ x : UntiltRing V (j (C.definingEquation p)), (∀ N, x ∈ J ^ N) → x = 0 := fun x hx =>
    IsHausdorff.haus (inferInstance : IsHausdorff J _) _ fun N => by
      rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]; exact hx N
  have h₂ : ∀ (a : sd.R) (s : S), Ideal.Quotient.mk _ s = sd.fch.ι a → η (sc.L.Φ s) = Ideal.Quotient.mk _ (j s) :=
    fun a s hs => by
      rw [← h₁ a s hs, ← sub_eq_zero]
      exact haus _ fun N => hη N _ _ 0 (by rw [sc.compat a s hs, sub_self, mul_zero, map_zero])
  have h₃ : ∀ s, η (sc.L.Φ s) = Ideal.Quotient.mk _ (j s) := fun s => by
    rw [← sub_eq_zero]
    refine haus _ fun N => ?_
    obtain ⟨a, y, hy⟩ := (sd.fch.modπ N).1 s
    obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (sd.fch.ι a)
    rw [← hsa, ← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hy
    obtain ⟨u, hu⟩ := hy
    have e : s = sa + C.monomial ^ N * y + u * C.definingEquation p := by rw [hu]; ring
    have e0 : Ideal.Quotient.mk (Ideal.span {j (C.definingEquation p)}) (j (C.definingEquation p)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have : η (sc.L.Φ s) - Ideal.Quotient.mk _ (j s) = Ideal.Quotient.mk (Ideal.span {j (C.definingEquation p)}) (j C.monomial) ^ N *
        (η (sc.L.Φ y) - Ideal.Quotient.mk _ (j y)) := by
      rw [e]
      simp only [map_add, map_mul, map_pow, h₂ a sa hsa, h₂ _ _ sd.hπ.symm, sc.L.map_equation_eq_unit_mul, hFF, e0]; ring
    rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx N)
  have hn : untiltRingNorm V _ (η sc.C'.monomial) = normAt V C j C.monomial := by
    have e := h₃ C.monomial
    rw [show sc.L.Φ C.monomial = sc.C'.monomial * sc.L.wπ from sc.L.hπ, map_mul] at e
    rw [normAt, ← untiltRingNorm_mk V hξ, ← e, untiltRingNorm_mul V hξ, untiltRingNorm_eq_one_of_isUnit V hξ (sc.L.wπ_unit.map η), mul_one]
  obtain ⟨j', h1, h2, h3⟩ := exists_liesOnChart_of_definingEquation_eq_zero V hAC sc.C' hξ η hFF
    (fun h0 => hj.normAt_monomial_ne_zero_wittVector (by rw [← hn, h0]; exact (untiltRingNorm_eq_zero_iff V hξ _).2 rfl)) (hn ▸ hj.normAt_monomial_lt_one_wittVector)
  exact ⟨j', h1, h3, fun s => by rw [← Ideal.Quotient.eq, h2, h₃]⟩

theorem DoubleChartSide.exists_isCenter_mem_spec_of_map_chartQuotient (sd : DoubleChartSide p C κ k K) {S' : Type u} [CommRing S'] {C' : StrictLogChart p n S'} (L : LogLift p C C')
    {A₁ : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₁) (hsub : spec A₁ ⊆ sd.blowupModel) (hle : sd.R ≤ A₁) (f : A₁ →+* ChartQuotient C')
    (hf : ∀ (a : sd.R) (s : S), Ideal.Quotient.mk _ s = sd.fch.ι a →
      f (Subalgebra.inclusion hle a) = Ideal.Quotient.mk _ (L.Φ s)) {j' : S' →+* WittVector p O} (hj : LiesOnChart V C' j') :
    ∃ R' ∈ spec A₁, sd.IsCenter V (j'.comp L.Φ) R' ∧ ∀ w, sd.HasValuesOf V w (j'.comp L.Φ) →
      ∀ (a : A₁) (s' : S'), Ideal.Quotient.mk _ s' = f a → w.v a = normAt V C' j' s' := by
  have hs : Ideal.span {(j'.comp L.Φ) (C.definingEquation p)} = Ideal.span {j' (C'.definingEquation p)} := by
    rw [RingHom.comp_apply, L.map_equation_eq_unit_mul, map_mul, span_singleton_isUnit_mul (L.v_unit.map j')]
  let θ : ChartQuotient C' →+* UntiltRing V ((j'.comp L.Φ) (C.definingEquation p)) := Ideal.quotientMap _ j'
    ((Ideal.span_singleton_le_iff_mem _).2 (by rw [Ideal.mem_comap, hs]; exact Ideal.mem_span_singleton_self _))
  obtain ⟨R', h1, h2, h3, -⟩ := (doubleChartSide_hasCenters V sd).ofExt _ A₁ (θ.comp f) (hj.comp_logLift_wittVector L) hA hsub hle
    fun a h s hs => congrArg θ (hf a s hs)
  refine ⟨R', h1, h2, fun w hw a s' e => ?_⟩
  have e1 : (θ.comp f) a = Ideal.Quotient.mk _ (j' s') := congrArg θ e.symm
  rw [h3 w hw a, e1, untiltRingNorm_mk V (hj.comp_logLift_wittVector L).isDistinguished_definingEquation_wittVector, untiltNorm_congr V hs]

theorem LogLiftChart.exists_isCenter_mem_spec_affineRing {j' : sc.S' →+* WittVector p O} (hj : LiesOnChart V sc.C' j') :
    ∃ R' ∈ spec sc.A', sd.IsCenter V (j'.comp sc.L.Φ) R' ∧ ∀ w, sd.HasValuesOf V w (j'.comp sc.L.Φ) →
      ∀ (a : sc.A') (s' : sc.S'), Ideal.Quotient.mk _ s' = sc.familyProperties.ι a → w.v a = normAt V sc.C' j' s' :=
  sd.exists_isCenter_mem_spec_of_map_chartQuotient V sc.L sc.chart sc.sub sc.le sc.familyProperties.ι (fun a s hs => (sc.compat a s hs).symm) hj

theorem DoubleChartSide.uniformizer_dvd_algebraMap_of_not_isUnit (sd : DoubleChartSide p C κ k K) {c : k} (hc : ¬ IsUnit c) : sd.π ∣ algebraMap k sd.R c := by
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 ((sd.b0.base.span_local (A := sd.R) (S := {(sd.π : K)})
    (x := algebraMap k K c)).2 fun R hR => sd.hFπ R ▸ sd.nn R (sd.hFX ▸ hR) c hc)
  exact ⟨y, Subtype.ext (by rw [mul_comm]; exact hy.symm)⟩

theorem LogLiftChart.exists_surjective_map_chartQuotient_monomial (g : sc.S') : ∃ f : sc.A' →+* (ChartQuotient ({ sc.C' with g := g } : StrictLogChart p n sc.S') ⧸
      Ideal.span {(Ideal.Quotient.mk (Ideal.span {({ sc.C' with g := g } : StrictLogChart p n sc.S').definingEquation p}) sc.C'.monomial)}),
    Function.Surjective f ∧ f (Subalgebra.inclusion sc.le sd.π) = 0 ∧ ∀ (a : sc.A') (s : sc.S'),
      Ideal.Quotient.mk _ s = sc.familyProperties.ι a → f a = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s) := by
  let ψ := (Ideal.Quotient.mk (Ideal.span {(Ideal.Quotient.mk (Ideal.span {({ sc.C' with g := g } : StrictLogChart p n sc.S').definingEquation p}) sc.C'.monomial)})).comp (Ideal.Quotient.mk _)
  have hx : ψ sc.C'.monomial = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hp : ψ ((p : sc.S') - sc.C'.monomial * g) = 0 := by
    have : Ideal.Quotient.mk (Ideal.span {({ sc.C' with g := g } : StrictLogChart p n sc.S').definingEquation p}) ((p : sc.S') - sc.C'.monomial * g) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [RingHom.comp_apply, this, map_zero]
  rw [map_sub, map_mul, hx, zero_mul, sub_zero] at hp
  let χ := Ideal.Quotient.lift (Ideal.span {sc.C'.definingEquation p}) ψ fun a ha => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    show ψ (y * ((p : sc.S') - sc.C'.monomial * sc.C'.g)) = 0
    rw [map_mul, map_sub, map_mul, hx, hp, zero_mul, sub_zero, mul_zero]
  refine ⟨χ.comp sc.familyProperties.ι, fun z => ?_, ?_, fun a s hs => by rw [RingHom.comp_apply, ← hs]; rfl⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, y, h⟩ := (sc.familyProperties.modπ 1).1 s
    refine ⟨r, ?_⟩
    rw [RingHom.comp_apply, ← sub_eq_zero, show Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s) = χ (Ideal.Quotient.mk _ s) from rfl,
      ← neg_sub, ← map_sub, h, neg_eq_zero]
    show ψ _ = 0
    rw [map_mul, pow_one, hx, zero_mul]
  · rw [RingHom.comp_apply, ← sc.compat _ _ sd.hπ.symm, show sc.L.Φ C.monomial = sc.C'.monomial * sc.L.wπ from sc.L.hπ]
    show ψ _ = 0
    rw [map_mul, hx, zero_mul]

theorem pointsCorrespond (hAC : MonicPolynomialsHaveRoots V) : PointsCorrespond V sc := by
  refine ⟨fun j R' hj h hR' => sc.exists_liesOnChart_liesOver_of_isCenter V hAC hj h hR', fun j' hj => ⟨hj.comp_logLift_wittVector sc.L, sc.exists_isCenter_mem_spec_affineRing V hj⟩, fun g => ?_⟩
  obtain ⟨f, hf, hπ, -⟩ := sc.exists_surjective_map_chartQuotient_monomial g
  let φ := sd.red.liftOfSurjective sd.red_surj ⟨f.comp (algebraMap k sc.A'), fun c hc => by
    obtain ⟨y, hy⟩ := sd.uniformizer_dvd_algebraMap_of_not_isUnit ((sd.red_ker c).1 hc)
    show f (algebraMap k sc.A' c) = 0
    rw [← (Subalgebra.inclusion sc.le).commutes, hy, map_mul, map_mul, hπ, zero_mul]⟩
  have e : φ.comp sd.red = f.comp (algebraMap k sc.A') := sd.red.liftOfSurjective_comp sd.red_surj _
  have := (sd.b0.base.chart sc.chart).2.2.2
  have h1 : (φ.comp sd.red).FiniteType :=
    e ▸ (RingHom.FiniteType.of_surjective f hf).comp (RingHom.finiteType_algebraMap.2 inferInstance)
  exact ⟨φ.toAlgebra, RingHom.FiniteType.of_comp_finiteType h1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
