import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.PolynomialApproximationFixingVars
open IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion MvPolynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.CotangentIndependence

theorem exists_quotient_lift_of_jacobianDet_dvd (p : ℕ) [Fact p.Prime] (hN : ExistsNewtonLiftFixingVars.{u} p) {R₀ E : Type u} [CommRing R₀] [CommRing E] {N : ℕ}
    [CharP (MvPolynomial (Fin N) R₀) p] {D : ℕ} {v : Fin D → MvPolynomial (Fin N) R₀} (hv : IsPBasis p v) {π : E}
    (hπ : IsAdicComplete (Ideal.span {π}) E) (φ : MvPolynomial (Fin N) R₀ →+* E) {l : ℕ} (F : Fin l → MvPolynomial (Fin N) R₀)
    (Dr : Fin l → IntDerivation (MvPolynomial (Fin N) R₀)) (M : ℕ) (j : E) (hj : j ∣ π ^ M)
    (hj' : π ^ (2 * M + 2) ∣ φ (jacobianDet Dr F) - j) (hF : ∀ i, π ^ (2 * M + 2) ∣ φ (F i)) (S : Set (Fin N))
    (hS : ∀ j, ∀ k ∈ S, (Dr j).1 (X k) = 0) :
    ∃ ψ : MvPolynomial (Fin N) R₀ ⧸ Ideal.span (Set.range F) →+* E, (∀ f, π ^ 2 ∣ ψ (Ideal.Quotient.mk _ f) - φ f) ∧
      ∀ k ∈ S, ψ (Ideal.Quotient.mk _ (X k)) = φ (X k) := by
  obtain ⟨ψ, h1, h2, h3⟩ := hN R₀ E N D v hv π hπ φ l F Dr M (2 * M + 2) (by omega)
    (dvd_pow_of_pow_succ_dvd_sub hπ hj ((pow_dvd_pow π (by omega)).trans hj')) hF S hS
  refine ⟨Ideal.Quotient.lift _ ψ fun a ha => ?_, fun f => (pow_dvd_pow π (by omega)).trans (h2 f), fun k hk => h3 k hk⟩
  have : Ideal.span (Set.range F) ≤ RingHom.ker ψ := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h1 i)
  exact this ha

section
variable (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {m N l D M : ℕ} {v : Fin D → PolynomialRingOverPolynomial κ m N}
  {F : Fin l → PolynomialRingOverPowerSeries κ m N} {Dr : Fin l → IntDerivation (PolynomialRingOverPowerSeries κ m N)} {π : PolynomialRingOverPowerSeries κ m N} {F0 : Fin l → PolynomialRingOverPolynomial κ m N}
  {D0 : Fin l → IntDerivation (PolynomialRingOverPolynomial κ m N)} {π0 : PolynomialRingOverPolynomial κ m N}

theorem exists_quotient_lift_of_parameterIdeal_approx (hN : ExistsNewtonLiftFixingVars.{u} p) (hv : IsPBasis p v) (hF : ∀ i, F i - mapCoeToPowerSeries κ m N (F0 i) ∈ parameterIdeal κ m N ^ (2 * M + 2))
    (hπ : π - mapCoeToPowerSeries κ m N π0 ∈ parameterIdeal κ m N ^ (2 * M + 2)) (hj : jacobianDet Dr F - mapCoeToPowerSeries κ m N (jacobianDet D0 F0) ∈ parameterIdeal κ m N ^ (2 * M + 2))
    (ht : ∀ i, parameter κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F))
    (hM : π ^ M ∈ Ideal.span {jacobianDet Dr F} ⊔ Ideal.span (Set.range F)) (S : Set (Fin N))
    (hS : ∀ j, ∀ k ∈ S, (D0 j).1 (X k) = 0)
    {E : Type u} [CommRing E] (lam : PolynomialRingOverPowerSeries κ m N →+* E) (hE : IsAdicComplete (Ideal.span {lam π}) E) (hlF : ∀ i, lam (F i) = 0) :
    ∃ be0 : PolynomialRingOverPolynomial κ m N ⧸ Ideal.span (Set.range F0) →+* E,
      (∀ x, lam π ^ 2 ∣ be0 (Ideal.Quotient.mk _ x) - lam (mapCoeToPowerSeries κ m N x)) ∧ lam π ^ 2 ∣ lam (mapCoeToPowerSeries κ m N π0) - lam π ∧
      lam π ∣ be0 (Ideal.Quotient.mk _ π0) ∧
      (∀ ε, ε - 1 ∈ Ideal.span {Ideal.Quotient.mk _ π0} ⊔ (polynomialParameterIdeal κ m N).map (Ideal.Quotient.mk _) → IsUnit (be0 ε)) ∧
      (∀ x, ∃ x0, lam π ∣ lam (mapCoeToPowerSeries κ m N x0) - lam x) ∧
      ∀ k ∈ S, be0 (Ideal.Quotient.mk _ (X k)) = lam (mapCoeToPowerSeries κ m N (X k)) := by
  have := charP_polynomialRingOverPolynomial p (κ := κ) (m := m) (N := N)
  have hlt : ∀ i, lam π ∣ lam (parameter κ N i) := fun i => map_dvd_map_of_mem_span_sup lam F hlF (ht i)
  have hφ : ∀ n x x0, x - mapCoeToPowerSeries κ m N x0 ∈ parameterIdeal κ m N ^ n → lam π ^ n ∣ lam (mapCoeToPowerSeries κ m N x0) - lam x := fun n x x0 h => by
    have := (pow_dvd_map_of_mem_span_pow _ lam _ hlt n h).neg_right
    rwa [map_sub, neg_sub] at this
  obtain ⟨be0, h, hX⟩ := exists_quotient_lift_of_jacobianDet_dvd p hN hv hE (lam.comp (mapCoeToPowerSeries κ m N)) F0 D0 M (lam (jacobianDet Dr F))
    (by rw [← map_pow]; exact map_dvd_map_of_mem_span_sup lam F hlF hM) (hφ _ _ _ hj) (fun i => by
      have := hφ _ _ _ (hF i)
      rwa [hlF, sub_zero] at this) S hS
  have h1 : lam π ^ 2 ∣ lam (mapCoeToPowerSeries κ m N π0) - lam π := (pow_dvd_pow _ (by omega)).trans (hφ _ _ _ hπ)
  have h2 := dvd_of_sq_dvd_sub_of_sq_dvd_sub (h π0) h1
  refine ⟨be0, h, h1, h2, fun ε hε => ?_, fun x => ?_, hX⟩
  · have hle : Ideal.span {Ideal.Quotient.mk _ π0} ⊔ (polynomialParameterIdeal κ m N).map (Ideal.Quotient.mk _) ≤
        (Ideal.span {lam π}).comap be0 := by
      refine sup_le (Ideal.span_le.2 ?_) ?_
      · rintro _ rfl; exact Ideal.mem_span_singleton.2 h2
      · rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Ideal.mem_span_singleton.2 ?_
        have h3 : lam π ∣ (lam.comp (mapCoeToPowerSeries κ m N)) (polynomialParameter κ N i) := by rw [RingHom.comp_apply, mapCoeToPowerSeries_polynomialParameter]; exact hlt i
        have := dvd_add ((dvd_pow_self _ two_ne_zero).trans (h (polynomialParameter κ N i))) h3
        rwa [sub_add_cancel] at this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hle hε)
    rw [RingHom.map_sub, map_one, sub_eq_iff_eq_add, add_comm] at hc
    rw [hc]; exact isUnit_one_add_mul hE c
  · obtain ⟨x0, hx⟩ := exists_sub_mapCoeToPowerSeries_mem_pow 1 x
    exact ⟨x0, by have := hφ 1 x x0 hx; rwa [pow_one] at this⟩

end

theorem exists_adicCompletion_ringEquiv_associated {P E B : Type u} [CommRing P] [CommRing E] [CommRing B] [IsNoetherianRing B] (a : E) (φ : P →+* E)
    (μ : P →+* B) (π0 : P) (ga0 : E →+* AdicCompletion (Ideal.span {μ π0}) B) (be1 : B →+* AdicCompletion (Ideal.span {a}) E)
    (h1 : ∀ x, algebraMap B _ (μ π0) ^ 2 ∣ ga0 (φ x) - algebraMap B _ (μ x)) (h2 : algebraMap B _ (μ π0) ∣ ga0 a)
    (h3 : ∀ x, algebraMap E _ a ^ 2 ∣ be1 (μ x) - algebraMap E _ (φ x))
    (h4 : algebraMap E (AdicCompletion (Ideal.span {a}) E) a ^ 2 ∣ algebraMap E _ (φ π0) - algebraMap E _ a)
    (h5 : ∀ y : E, ∃ x, algebraMap E (AdicCompletion (Ideal.span {a}) E) a ∣ algebraMap E _ (φ x) - algebraMap E _ y)
    (h6 : ∀ d : B, ∃ x, μ π0 ∣ d - μ x) :
    ∃ e : AdicCompletion (Ideal.span {a}) E ≃+* AdicCompletion (Ideal.span {μ π0}) B,
      Associated (e (algebraMap E _ a)) (algebraMap B _ (μ π0)) ∧
      ∀ (d : B) (y : E), be1 d = algebraMap E _ y → e (algebraMap E _ y) = algebraMap B _ d := by
  have hE := isAdicComplete_adicCompletion_span_singleton a
  have hB := isAdicComplete_adicCompletion_span_singleton (μ π0)
  have := isNoetherianRing_adicCompletion_span_singleton (μ π0)
  obtain ⟨ga, hga⟩ := exists_ringHom_adicCompletion_extend (Ideal.span {a}) (Ideal.span {algebraMap B _ (μ π0)}) ga0 (by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]; exact h2)
  obtain ⟨be, hbe⟩ := exists_ringHom_adicCompletion_extend (Ideal.span {μ π0}) (Ideal.span {algebraMap E _ a}) be1 (by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]; exact dvd_of_sq_dvd_sub_of_sq_dvd_sub (h3 π0) h4)
  obtain ⟨hbij, hass⟩ := bijective_and_associated_of_sq_dvd_sub hE hB be ga ((algebraMap E _).comp φ) ((algebraMap B _).comp μ) π0 rfl h4
    (fun x => by rw [RingHom.comp_apply, hbe]; exact h3 x) (fun x => by rw [RingHom.comp_apply, hga]; exact h1 x)
    (by rw [hga]; exact h2)
    (fun y => by
      obtain ⟨r, hr⟩ := exists_pow_dvd_sub_algebraMap_adicCompletion a 1 y
      obtain ⟨x, hx⟩ := h5 r
      rw [pow_one] at hr
      exact ⟨x, by convert dvd_sub hr hx using 1; rw [RingHom.comp_apply]; ring⟩)
    (fun y => by
      obtain ⟨d, hd⟩ := exists_pow_dvd_sub_algebraMap_adicCompletion (μ π0) 1 y
      obtain ⟨x, hx⟩ := h6 d
      have h7 := map_dvd (algebraMap B (AdicCompletion (Ideal.span {μ π0}) B)) hx
      rw [pow_one] at hd
      rw [map_sub] at h7
      exact ⟨x, by convert dvd_add hd h7 using 1; rw [RingHom.comp_apply]; ring⟩)
  refine ⟨(RingEquiv.ofBijective be hbij).symm, ?_, fun d y hy => ?_⟩
  · have h8 := hass.symm.map (RingEquiv.ofBijective be hbij).symm
    have e := (RingEquiv.ofBijective be hbij).symm_apply_apply (algebraMap B _ (μ π0))
    rw [RingEquiv.ofBijective_apply] at e
    rwa [e] at h8
  · rw [← hy, ← hbe d]
    exact (RingEquiv.ofBijective be hbij).symm_apply_apply (algebraMap B _ d)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.CotangentIndependence

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.CotangentIndependence

set_option maxHeartbeats 600000 in
theorem existsFiniteTypeModelOfAdicCompletion_of_newtonLift (p : ℕ) [Fact p.Prime] (hN : ExistsNewtonLiftFixingVars.{u} p) : ExistsFiniteTypeModelOfAdicCompletion.{u} p := by
  intro κ _ _ hκ m N l F Dr π M ι col hcol hDc ht hM
  classical
  have hreg : IsRegularAwayFrom (1 : PolynomialRingOverPolynomial κ m N) := fun q _ _ => inferInstance
  obtain ⟨D, v, hv0, hv, hvX⟩ := exists_isPBasis_forall_X_mem p (m := m) (N := N) hκ
  obtain ⟨F0, D0, π0, hF, hπ, hj, ht0, hM0, hD0⟩ := exists_polynomial_approx_fixing_vars p hv0 F Dr π M (2 * M + 2) ht hM (Set.range col)
    (fun k _ => hvX k) (by rintro j _ ⟨i, rfl⟩; exact hDc j i)
  let A := PolynomialRingOverPolynomial κ m N ⧸ Ideal.span (Set.range F0)
  let mk : PolynomialRingOverPolynomial κ m N →+* A := Ideal.Quotient.mk _
  have hmk : ∀ i, mk (F0 i) = 0 := fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  have hmap : ∀ x y, x ∈ (Ideal.span {y} ⊔ Ideal.span (Set.range F0)) ⊔ polynomialParameterIdeal κ m N ^ (2 * M + 2) →
      mk x ∈ Ideal.span {mk y} ⊔ ((polynomialParameterIdeal κ m N).map mk) ^ (2 * M + 2) := fun x y h => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    rw [map_add, ← Ideal.map_pow]
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (map_dvd_map_of_mem_span_sup mk F0 hmk ha)))
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hb))
  obtain ⟨ε, hε1, hε2, hε3⟩ := exists_mul_dvd_of_le_span_sup_pow ((polynomialParameterIdeal κ m N).map mk) (Ideal.FG.map (Submodule.fg_span (Set.finite_range _)) mk) (mk π0)
    (mk (jacobianDet D0 F0)) M (2 * M + 2) (by omega) (by
      conv_lhs => rw [Ideal.map_span]
      rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hmap _ _ (ht0 i)) (by rw [← map_pow]; exact hmap _ _ hM0)
  let B := Localization.Away ε
  let b : A →+* B := algebraMap A B
  have hu : IsUnit (b ε) := IsLocalization.Away.algebraMap_isUnit ε
  have hbt : ∀ t ∈ (polynomialParameterIdeal κ m N).map mk, b (mk π0) ∣ b t := fun t h => by
    have := map_dvd b (hε2 t h)
    rwa [map_mul, hu.dvd_mul_left] at this
  have hbj : b (mk (jacobianDet D0 F0)) ∣ b (mk π0) ^ M := by
    have := map_dvd b hε3
    rwa [map_mul, hu.dvd_mul_left, map_pow] at this
  have hbε : b (mk π0) ∣ b ε - 1 := by
    obtain ⟨x, hx, y, hy, h⟩ := Submodule.mem_sup.1 hε1
    rw [← b.map_one, ← b.map_sub, ← h, b.map_add]
    exact dvd_add (map_dvd b (Ideal.mem_span_singleton.1 hx)) (hbt y hy)
  have hft : Algebra.FiniteType κ B :=
    Algebra.FiniteType.trans (S := A) (Algebra.FiniteType.trans (S := PolynomialRingOverPolynomial κ m N)
      (Algebra.FiniteType.trans (S := MvPolynomial (Fin m) κ) inferInstance inferInstance) inferInstance) inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing κ B
  have : Finite ι := Finite.of_injective col hcol
  refine ⟨B, inferInstance, inferInstance, hft, b (mk π0), fun i => b (mk (X (col i))),
    isSncAwayFrom_localization_of_jacobianDet_dvd hreg F0 D0 _ ε M hε3 (fun i => X (col i)) (fun i => pderivIntDerivation (col i)) (fun j i => hD0 j _ ⟨i, rfl⟩)
      (fun i i' => by rw [pderivIntDerivation_X]; simp [hcol.eq_iff]), ?_⟩
  let E := PolynomialRingOverPowerSeries κ m N ⧸ Ideal.span (Set.range F)
  let q : PolynomialRingOverPowerSeries κ m N →+* E := Ideal.Quotient.mk _
  have hq : ∀ i, q (F i) = 0 := fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨ga0, g1, g2⟩ := exists_ringHom_quotient_polynomialRingOverPowerSeries p hv hF hπ hj ((algebraMap B (AdicCompletion (Ideal.span {b (mk π0)}) B)).comp (b.comp mk))
    (isAdicComplete_adicCompletion_span_singleton (b (mk π0)))
    (fun i => map_dvd (algebraMap B _) (hbt _ (Ideal.mem_map_of_mem mk (Ideal.subset_span ⟨i, rfl⟩))))
    (fun i => by rw [RingHom.comp_apply, RingHom.comp_apply, hmk, map_zero, map_zero])
    (by have := map_dvd (algebraMap B (AdicCompletion (Ideal.span {b (mk π0)}) B)) hbj; rwa [map_pow] at this)
  obtain ⟨be0, b1, b2, -, b4, b5, b6⟩ := exists_quotient_lift_of_parameterIdeal_approx p hN hv0 hF hπ hj ht hM (Set.range col) hD0
    ((algebraMap E (AdicCompletion (Ideal.span {q π}) E)).comp q) (isAdicComplete_adicCompletion_span_singleton (q π))
    (fun i => by rw [RingHom.comp_apply, hq, map_zero])
  have hbeε := b4 ε hε1
  have hl : ∀ x, IsLocalization.Away.lift ε hbeε ((b.comp mk) x) = be0 (mk x) := fun x =>
    IsLocalization.Away.lift_eq ε hbeε (mk x)
  obtain ⟨e, he1, he2⟩ := exists_adicCompletion_ringEquiv_associated (q π) (q.comp (mapCoeToPowerSeries κ m N)) (b.comp mk) π0 ga0 (IsLocalization.Away.lift ε hbeε) g1 g2
    (fun x => by rw [hl]; exact b1 x) b2
    (fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact b5 x)
    (fun d => by
      obtain ⟨a, ha⟩ := exists_dvd_sub_algebraMap_localizationAway ε _ hbε d
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨x, ha⟩)
  refine ⟨e, he1, fun i => he2 _ _ ?_⟩
  have h7 := hl (X (col i))
  rw [RingHom.comp_apply] at h7
  rw [h7, b6 _ ⟨i, rfl⟩]
  simp [mapCoeToPowerSeries]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
