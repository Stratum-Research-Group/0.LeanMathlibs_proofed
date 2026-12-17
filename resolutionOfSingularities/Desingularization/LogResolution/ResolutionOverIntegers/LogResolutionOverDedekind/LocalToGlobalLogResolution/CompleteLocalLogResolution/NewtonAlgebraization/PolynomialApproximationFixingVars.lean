import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.CotangentLinearIndependent
import Desingularization.LogResolution.JacobianAlgebraization.JacobianAlgebraization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.JacobianCriterionSufficient
import Desingularization.LogResolution.JacobianAlgebraization.PBasisMvPowerSeries
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
open IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.JacobianResolution.ParameterIdealCompletion MvPolynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.CotangentIndependence

noncomputable def pderivIntDerivation {R₀ : Type u} [CommRing R₀] {N : ℕ} (k : Fin N) : IntDerivation (MvPolynomial (Fin N) R₀) :=
  ⟨(pderiv k).toLinearMap.toAddMonoidHom, fun a b => by
    change pderiv k (a * b) = a * pderiv k b + b * pderiv k a
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]⟩

theorem pderivIntDerivation_X {R₀ : Type u} [CommRing R₀] {N : ℕ} (k k' : Fin N) :
    (pderivIntDerivation (R₀ := R₀) k).1 (X k') = if k' = k then 1 else 0 := by
  change pderiv k (X k') = _
  rw [pderiv_X, Pi.single_apply]

theorem jacobianDet_append_of_dual_derivations {R : Type u} [CommRing R] {l r : ℕ} (F : Fin l → R) (D : Fin l → IntDerivation R) (y : Fin r → R)
    (δ : Fin r → IntDerivation R) (h0 : ∀ j k, (D j).1 (y k) = 0) (h1 : ∀ k k', (δ k').1 (y k) = if k = k' then 1 else 0) :
    jacobianDet (Fin.append D δ) (Fin.append F y) = jacobianDet D F := by
  unfold jacobianDet
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm]
  have e : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (Matrix.of fun i j => (Fin.append D δ j).1 (Fin.append F y i)) =
      Matrix.fromBlocks (Matrix.of fun i j => (D j).1 (F i)) (Matrix.of fun i j => (δ j).1 (F i)) 0 1 := by
    ext (i | i) (j | j) <;> simp [h0, h1, Matrix.one_apply]
  rw [e, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem isSncAwayFrom_localization_of_jacobianDet_dvd {P : Type u} [CommRing P] [IsNoetherianRing P] (hP : IsRegularAwayFrom (1 : P)) {l : ℕ}
    (F0 : Fin l → P) (D0 : Fin l → IntDerivation P) (π ε : P ⧸ Ideal.span (Set.range F0)) (M : ℕ)
    (h : Ideal.Quotient.mk _ (jacobianDet D0 F0) ∣ ε * π ^ M) {ι : Type} [Finite ι] [DecidableEq ι] (y : ι → P) (δ : ι → IntDerivation P)
    (hD : ∀ j i, (D0 j).1 (y i) = 0) (hδ : ∀ i i', (δ i').1 (y i) = if i = i' then 1 else 0) :
    IsSncAwayFrom (algebraMap _ (Localization.Away ε) π)
      (fun i => algebraMap _ (Localization.Away ε) (Ideal.Quotient.mk (Ideal.span (Set.range F0)) (y i))) := by
  classical
  have := Fintype.ofFinite ι
  intro q _ hq
  let mk : P →+* P ⧸ Ideal.span (Set.range F0) := Ideal.Quotient.mk _
  let Q := q.comap (algebraMap (P ⧸ Ideal.span (Set.range F0)) (Localization.Away ε))
  have hε : ε ∉ Q := fun hε =>
    ‹q.IsPrime›.ne_top (q.eq_top_of_isUnit_mem hε (IsLocalization.Away.algebraMap_isUnit ε))
  let q' := Q.comap mk
  have hjq : jacobianDet D0 F0 ∉ q' := fun hj => by
    have h2 : ε * π ^ M ∈ Q := Ideal.mem_of_dvd _ h hj
    rcases (inferInstance : Q.IsPrime).mem_or_mem h2 with h3 | h3
    · exact hε h3
    · exact hq ((inferInstance : Q.IsPrime).mem_of_pow_mem M h3)
  have hmk0 : ∀ i, mk (F0 i) = 0 := fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  have hFq : ∀ i, F0 i ∈ q' := fun i => by
    show mk (F0 i) ∈ Q
    rw [hmk0]; exact Q.zero_mem
  let S : Finset ι := Finset.univ.filter fun i => y i ∈ q'
  let e : Fin S.card ≃ S := S.equivFin.symm
  let G : Fin (l + S.card) → P := Fin.append F0 fun k => y (e k)
  let Δ : Fin (l + S.card) → IntDerivation P := Fin.append D0 fun k => δ (e k)
  have hG : ∀ i, G i ∈ q' := fun i => Fin.addCases (fun j => by simpa [G] using hFq j)
    (fun k => by simpa [G] using (Finset.mem_filter.1 (e k).2).2) i
  have hjac : jacobianDet Δ G = jacobianDet D0 F0 := jacobianDet_append_of_dual_derivations F0 D0 _ _ (fun j k => hD j _) fun k k' => by
    rw [hδ]
    by_cases hk : k = k'
    · subst hk; simp
    · have : ((e k : ι)) ≠ e k' := fun h' => hk (e.injective (Subtype.ext h'))
      simp [hk, this]
  let R' := Localization.AtPrime q'
  have hR' : IsRegularLocalRing R' :=
    hP q' fun h1 => (inferInstance : q'.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hmem : ∀ i, algebraMap P R' (G i) ∈ maximalIdeal R' := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R' q' _).2 (hG i)
  have hind : IsCotangentLinearIndependent (fun i => algebraMap P R' (G i)) :=
    (linearIndependent_toCotangent_iff _ hmem).1 (JacobianCriterion.linearIndependent_toCotangent_of_jacobianDet_not_mem q' G Δ hG (by rw [hjac]; exact hjq) (fun i => ⟨_, hmem i⟩) fun _ => rfl)
  let K : Ideal R' := (RingHom.ker mk).map (algebraMap P R')
  let e1 := JacobianCriterion.localizationAtPrimeQuotientKerEquiv mk Ideal.Quotient.mk_surjective Q
  let e2 := (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers ε) q).toRingEquiv
  let φ' : R' →+* Localization.AtPrime q :=
    ((e2 : Localization.AtPrime Q →+* Localization.AtPrime q).comp (e1 : R' ⧸ K →+* Localization.AtPrime Q)).comp
      (Ideal.Quotient.mk K)
  have hsurj : Function.Surjective φ' := by
    simp only [φ', RingHom.coe_comp, RingHom.coe_coe]
    exact (e2.surjective.comp e1.surjective).comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker φ' = Ideal.span (Set.range fun i => algebraMap P R' (F0 i)) := by
    ext x
    simp only [RingHom.mem_ker, φ', RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, K, mk, Ideal.mk_ker, Ideal.map_span]
    rw [← Set.range_comp]; rfl
  have hφ' : ∀ z : P, φ' (algebraMap P R' z) = algebraMap (Localization.Away ε) (Localization.AtPrime q)
      (algebraMap _ (Localization.Away ε) (mk z)) := fun z => by
    have h1 : e1 (Ideal.Quotient.mk K (algebraMap P R' z)) = algebraMap _ (Localization.AtPrime Q) (mk z) := by
      exact Localization.localRingHom_to_map (Q.comap mk) Q mk rfl z
    simp only [φ', RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, h1]
    rw [← IsScalarTower.algebraMap_apply]
    exact (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers ε) q).commutes _
  have hFm : ∀ i, algebraMap P R' (F0 i) ∈ maximalIdeal R' := fun i => by simpa [G] using hmem (Fin.castAdd _ i)
  have hindF : IsCotangentLinearIndependent (fun i => algebraMap P R' (F0 i)) := by
    refine ⟨hFm, fun r hr i => ?_⟩
    have := hind.2 (Fin.append r 0) (by rw [Fin.sum_univ_add]; simpa [G] using hr) (Fin.castAdd _ i)
    simpa using this
  have hO : IsRegularLocalRing (Localization.AtPrime q) := by
    have h1 := JacobianCriterion.isRegularLocalRing_quotient_span_of_linearIndependent (fun i => (⟨_, hFm i⟩ : maximalIdeal R')) ((linearIndependent_toCotangent_iff _ hFm).2 hindF)
    exact @IsRegularLocalRing.of_ringEquiv _ _ h1 _ _
      ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))
  have hindX := isCotangentLinearIndependent_map_of_ker_eq_span φ' hsurj (fun i => algebraMap P R' (F0 i)) (fun k => algebraMap P R' (y (e k))) hker
    (by convert hind using 1; funext i; refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;> simp [G])
  obtain ⟨l', w, hrs⟩ := exists_isRegularParameterSystem_append _ hindX
  let z := Fin.append (fun k => φ' (algebraMap P R' (y (e k)))) w
  let τ : S → Fin (S.card + l') := fun s => Fin.castAdd l' (e.symm s)
  have hzτ : ∀ s : S, z (τ s) = φ' (algebraMap P R' (y s)) := fun s => by simp [z, τ]
  have ha : ∀ j k, (if h : j ∈ S then (if k = τ ⟨j, h⟩ then 1 else 0) else 0 : ℕ) ≠ 0 →
      ∃ h : j ∈ S, k = τ ⟨j, h⟩ := by
    intro j k hk
    by_cases hj : j ∈ S
    · rw [dif_pos hj] at hk
      by_cases hk' : k = τ ⟨j, hj⟩
      · exact ⟨hj, hk'⟩
      · rw [if_neg hk'] at hk; exact absurd rfl hk
    · rw [dif_neg hj] at hk; exact absurd rfl hk
  refine ⟨hO, S.card + l', z, 0, fun j k => if h : j ∈ S then (if k = τ ⟨j, h⟩ then 1 else 0) else 0, hrs, by simp,
    fun j => ?_, fun j k _ => ?_, fun j k k' _ _ hk hk' => ?_, fun j j' k _ hk hk' => ?_⟩
  · by_cases hj : j ∈ S
    · have hp : (∏ k, z k ^ (if h : j ∈ S then (if k = τ ⟨j, h⟩ then 1 else 0) else 0 : ℕ)) = z (τ ⟨j, hj⟩) := by
        simp [hj, pow_ite, Finset.prod_ite_eq']
      rw [hp, hzτ, hφ']
    · have hp : (∏ k, z k ^ (if h : j ∈ S then (if k = τ ⟨j, h⟩ then 1 else 0) else 0 : ℕ)) = 1 := by
        simp [hj]
      rw [hp, Ideal.span_singleton_one, Ideal.span_singleton_eq_top]
      have hu := (IsLocalization.map_units R'
        (⟨y j, fun h' => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)⟩ : q'.primeCompl)).map φ'
      rwa [hφ'] at hu
  · dsimp only; split_ifs <;> omega
  · obtain ⟨h1, rfl⟩ := ha j k hk
    obtain ⟨h2, rfl⟩ := ha j k' hk'
    rfl
  · obtain ⟨h1, hk1⟩ := ha j k hk
    obtain ⟨h2, hk2⟩ := ha j' k hk'
    have h3 : e.symm ⟨j, h1⟩ = e.symm ⟨j', h2⟩ := Fin.castAdd_injective _ _ (hk1.symm.trans hk2)
    exact congrArg Subtype.val (e.symm.injective h3)

variable (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {m N : ℕ}

theorem exists_isPBasis_forall_X_mem (hκ : (frobenius κ p).Finite) :
    ∃ (D : ℕ) (v : Fin D → PolynomialRingOverPolynomial κ m N), IsPBasis p v ∧ IsPBasis p (mapCoeToPowerSeries κ m N ∘ v) ∧ ∀ k, ∃ i, v i = X k := by
  have : CharP (PowerSeriesRing κ m) p := charP_of_injective_ringHom (f := MvPowerSeries.C) MvPowerSeries.C_injective p
  obtain ⟨⟨e, s, hs⟩, -⟩ := PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ hκ
  have ha := JacobianCriterion.isPBasis_mvPolynomial (σ := Fin N) (JacobianCriterion.isPBasis_mvPolynomial (σ := Fin m) hs)
  have hb := JacobianCriterion.isPBasis_mvPolynomial (σ := Fin N) (JacobianCriterion.isPBasis_mvPowerSeries (σ := Fin m) hs)
  let E := (Fintype.equivFin ((Fin e ⊕ Fin m) ⊕ Fin N)).symm
  refine ⟨_, _, JacobianCriterion.isPBasis_comp_equiv ha E, ?_, fun k => ⟨E.symm (Sum.inr k), by simp⟩⟩
  convert JacobianCriterion.isPBasis_comp_equiv hb E using 1
  rw [← Function.comp_assoc]
  congr 1
  funext x
  rcases x with (x | x) | x <;> simp [mapCoeToPowerSeries]

theorem exists_polynomial_approx_fixing_vars {D : ℕ} {v : Fin D → PolynomialRingOverPolynomial κ m N} (hv : IsPBasis p v) {l : ℕ} (F : Fin l → PolynomialRingOverPowerSeries κ m N)
    (Dr : Fin l → IntDerivation (PolynomialRingOverPowerSeries κ m N)) (π : PolynomialRingOverPowerSeries κ m N) (M n : ℕ) (ht : ∀ i, parameter κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F))
    (hM : π ^ M ∈ Ideal.span {jacobianDet Dr F} ⊔ Ideal.span (Set.range F)) (S : Set (Fin N)) (hvS : ∀ k ∈ S, ∃ i, v i = X k)
    (hS : ∀ j, ∀ k ∈ S, (Dr j).1 (X k) = 0) :
    ∃ (F0 : Fin l → PolynomialRingOverPolynomial κ m N) (D0 : Fin l → IntDerivation (PolynomialRingOverPolynomial κ m N)) (π0 : PolynomialRingOverPolynomial κ m N),
      (∀ i, F i - mapCoeToPowerSeries κ m N (F0 i) ∈ parameterIdeal κ m N ^ n) ∧ π - mapCoeToPowerSeries κ m N π0 ∈ parameterIdeal κ m N ^ n ∧
      jacobianDet Dr F - mapCoeToPowerSeries κ m N (jacobianDet D0 F0) ∈ parameterIdeal κ m N ^ n ∧
      (∀ i, polynomialParameter κ N i ∈ (Ideal.span {π0} ⊔ Ideal.span (Set.range F0)) ⊔ polynomialParameterIdeal κ m N ^ n) ∧
      π0 ^ M ∈ (Ideal.span {jacobianDet D0 F0} ⊔ Ideal.span (Set.range F0)) ⊔ polynomialParameterIdeal κ m N ^ n ∧
      ∀ j, ∀ k ∈ S, (D0 j).1 (X k) = 0 := by
  classical
  have := charP_polynomialRingOverPowerSeries p (κ := κ) (m := m) (N := N)
  have := charP_polynomialRingOverPolynomial p (κ := κ) (m := m) (N := N)
  choose F0 hF0 using fun i => exists_sub_mapCoeToPowerSeries_mem_pow (n + 1) (F i)
  obtain ⟨π0, hπ⟩ := exists_sub_mapCoeToPowerSeries_mem_pow n π
  choose a ha using fun j i => exists_sub_mapCoeToPowerSeries_mem_pow n ((Dr j).1 (mapCoeToPowerSeries κ m N (v i)))
  let a' : Fin l → Fin D → PolynomialRingOverPolynomial κ m N := fun j i => if (Dr j).1 (mapCoeToPowerSeries κ m N (v i)) = 0 then 0 else a j i
  have ha' : ∀ j i, (Dr j).1 (mapCoeToPowerSeries κ m N (v i)) - mapCoeToPowerSeries κ m N (a' j i) ∈ parameterIdeal κ m N ^ n := fun j i => by
    by_cases h0 : (Dr j).1 (mapCoeToPowerSeries κ m N (v i)) = 0
    · simp only [a', if_pos h0, h0, map_zero, sub_zero]; exact Ideal.zero_mem _
    · simp only [a', if_neg h0]; exact ha j i
  choose D0 hD0 using fun j => exists_intDerivation_apply_eq_of_isPBasis p hv (a' j)
  have hF : ∀ i, F i - mapCoeToPowerSeries κ m N (F0 i) ∈ parameterIdeal κ m N ^ n := fun i => Ideal.pow_le_pow_right n.le_succ (hF0 i)
  have hd : ∀ j f, (Dr j).1 (mapCoeToPowerSeries κ m N f) - mapCoeToPowerSeries κ m N ((D0 j).1 f) ∈ parameterIdeal κ m N ^ n := fun j f =>
    derivation_mem_of_isPBasis p hv (mapCoeToPowerSeries κ m N) ((Dr j).1.comp (mapCoeToPowerSeries κ m N).toAddMonoidHom - (mapCoeToPowerSeries κ m N).toAddMonoidHom.comp (D0 j).1)
      (fun a b => by
        simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
          map_mul, (Dr j).2, (D0 j).2, map_add]
        ring) _ (fun i => by
        simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, hD0]
        exact ha' j i) f
  have hj : jacobianDet Dr F - mapCoeToPowerSeries κ m N (jacobianDet D0 F0) ∈ parameterIdeal κ m N ^ n := jacobianDet_sub_map_mem _ _ D0 F0 Dr F fun i j => by
    have := add_mem (intDerivation_mem_pow_of_mem_pow_succ (Dr j) _ n (hF0 i)) (hd j (F0 i))
    convert this using 1
    rw [map_sub]; ring
  refine ⟨F0, D0, π0, hF, hπ, hj, fun i => mem_sup_polynomialParameterIdeal_pow_of_map_mem n _ _ ?_, mem_sup_polynomialParameterIdeal_pow_of_map_mem n _ _ ?_, fun j k hk => ?_⟩
  · rw [mapCoeToPowerSeries_polynomialParameter]; exact span_sup_span_le_map_sup_parameterIdeal_pow n F F0 π π0 hF hπ (ht i)
  · have h1 := span_sup_span_le_map_sup_parameterIdeal_pow n F F0 _ _ hF hj hM
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow π (mapCoeToPowerSeries κ m N π0) M
    have e : mapCoeToPowerSeries κ m N (π0 ^ M) = π ^ M - (π - mapCoeToPowerSeries κ m N π0) * q := by rw [← hq, map_pow]; ring
    rw [e]; exact sub_mem h1 (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ hπ))
  · obtain ⟨i, hi⟩ := hvS k hk
    have h0 : (Dr j).1 (mapCoeToPowerSeries κ m N (v i)) = 0 := by rw [hi]; simpa [mapCoeToPowerSeries] using hS j k hk
    rw [← hi, hD0]; simp only [a', if_pos h0]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.CotangentIndependence
