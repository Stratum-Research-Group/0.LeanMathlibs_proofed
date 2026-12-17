import Foliation.Curves.LocalToGlobal.FlatLocalAscent
import Foliation.Curves.GlobalStep.SeidenbergIntegralClosure
import Foliation.Curves.GlobalStep.RootExtensionIntegralClosure

namespace Foliation.Curves.LocalToGlobal
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels IsLocalRing GlobalStep LocalToGlobal

universe u

set_option linter.style.haveILetI false

attribute [local instance] isScalarTower_subalgebra

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem vgDataAt_ascend_intermediateField {k K T : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field T] [Algebra K T]
    [Algebra k T] [IsScalarTower k K T] [FiniteDimensional K T] [IsGalois K T] (y : Subalgebra k K)
    [IsLocalRing y] [IsNoetherianRing y] [IsIntegrallyClosed y] [IsFractionRing y K]
    (F : IntermediateField K T) {m s : ℕ} (U : Fin s → K) (w : Fin s → T) (hm : 0 < m)
    (hU : ∀ j, U j ∈ y ∧ U j ≠ 0 ∧ (U j)⁻¹ ∈ y) (hw : ∀ j, w j ^ m = algebraMap K T (U j))
    (hsup : F ⊔ IntermediateField.adjoin K (Set.range w) = ⊤)
    (D : Derivation k K K) (l fπ : K) {r : ℕ} (n : Fin r → F) (a : Fin r → ℕ) (c0 : Fin r → ℤ)
    (hVG : ∀ MF : Ideal (integralClosureSubalgebra y F), MF.IsMaximal → KummerVeryGoodDataAt D l fπ n a c0 (integralClosureSubalgebra y F) MF) :
    ∀ M : Ideal (integralClosureSubalgebra y T), M.IsMaximal →
      KummerVeryGoodDataAt D l fπ (fun i => (n i : T)) a c0 (integralClosureSubalgebra y T) M := by
  classical
  have := perfectBaseField_of_charZero' k
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : CharZero T := charZero_of_injective_algebraMap (algebraMap k T).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set Ot : Subalgebra k T := integralClosureSubalgebra y T with hOtdef
  have hOt : (Ot : Set T) = integralClosureSet (L := T) y := coe_integralClosureSubalgebra y T
  set OF : Subalgebra k F := integralClosureSubalgebra y F with hOFdef
  have hOF : (OF : Set F) = integralClosureSet (L := F) y := coe_integralClosureSubalgebra y F
  intro M hM
  haveI := hM.isPrime
  let incl : OF →+* Ot :=
    { toFun := fun x => ⟨((x : F) : T), (mem_integralClosureSubalgebra_coe_iff y F (x : F)).2 x.2⟩
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl, map_zero' := Subtype.ext rfl,
      map_add' := fun _ _ => Subtype.ext rfl }
  set MF : Ideal OF := M.comap incl with hMFdef
  haveI : MF.IsPrime := Ideal.comap_isPrime incl M
  have hMF : MF.IsMaximal := by
    rw [isMaximal_iff_comap_baseToIntegralClosure_eq_maximalIdeal y OF hOF]
    rw [hMFdef, Ideal.comap_comap]
    have : incl.comp (baseToIntegralClosure y OF hOF) = baseToIntegralClosure y Ot hOt := RingHom.ext fun _ => Subtype.ext rfl
    rw [this]; exact (isMaximal_iff_comap_baseToIntegralClosure_eq_maximalIdeal y Ot hOt M).1 hM
  obtain ⟨-, ⟨u, hu0, huS, huiS, hfu⟩, hregF, hv2a, hv2b, hv4⟩ := hVG MF hMF
  haveI : IsRegularLocalRing (Desingularization.LogRegularModels.localizationAt OF MF) := hregF
  haveI : IsLocalRing (Desingularization.LogRegularModels.localizationAt OF MF) := hregF.toIsLocalRing
  haveI : IsLocalRing (Desingularization.LogRegularModels.localizationAt Ot M) := Localizations.isLocalSubalgebra_iff_isLocalRing.1 (Localizations.isLocalSubalgebra_localizationAt hM.isPrime)
  obtain ⟨φ, hφ, hloc, hfl, hmm, halg⟩ := kummerNormalizationLocallyFlatUnramified k K T y inferInstance inferInstance inferInstance inferInstance
    F m s U w hm hU hw hsup Ot OF hOt hOF M MF hM (fun x hx hx' => Iff.rfl)
  set ι : F →ₐ[k] T := F.val.restrictScalars k with hι
  have hφ' : ∀ z, (φ z : T) = ι (z : F) := hφ
  letI := φ.toAlgebra
  haveI : IsLocalHom φ := hloc
  haveI : IsLocalHom (algebraMap (Desingularization.LogRegularModels.localizationAt OF MF) (Desingularization.LogRegularModels.localizationAt Ot M)) := hloc
  haveI : Module.Flat (Desingularization.LogRegularModels.localizationAt OF MF) (Desingularization.LogRegularModels.localizationAt Ot M) := hfl
  have halg' := halg hloc
  haveI : IsNoetherianRing (Desingularization.LogRegularModels.localizationAt Ot M) := isNoetherianRing_localizationAt_integralClosureSubalgebra y M
  have hregT : IsRegularLocalRing (Desingularization.LogRegularModels.localizationAt Ot M) := isRegularLocalRing_of_map_maximalIdeal_eq hmm
  have hmap : ∀ x : F, x ∈ Desingularization.LogRegularModels.localizationAt OF MF → ι x ∈ Desingularization.LogRegularModels.localizationAt Ot M := fun x hx => by
    have := (φ ⟨x, hx⟩).2; rwa [hφ'] at this
  have hdesc : ∀ x : F, ι x ∈ Desingularization.LogRegularModels.localizationAt Ot M → x ∈ Desingularization.LogRegularModels.localizationAt OF MF := fun x hx => by
    obtain ⟨a', b', ha', hb', hb0, hab⟩ := exists_mul_eq_of_integralClosureSubalgebra y F x
    exact mem_of_flat_of_map_mem ι _ _ φ hφ' hfl (mem_localizationAt_of_mem _ _ ha') (mem_localizationAt_of_mem _ _ hb') hb0 hab hx
  refine ⟨hM, ⟨ι u, (map_ne_zero_iff ι ι.injective).2 hu0, hmap _ huS, by rw [← map_inv₀]; exact hmap _ huiS, ?_⟩,
    hregT, fun i => ?_, fun c hc hsum i => ?_, ?_⟩
  ·
    have e1 : algebraMap K T fπ = ι (algebraMap K F fπ) := rfl
    rw [e1, hfu, map_mul, map_prod]
    simp only [map_pow]; rfl
  ·
    refine ⟨hmap _ (hv2a i).1, ?_⟩
    rcases (hv2a i).2 with h | h
    · left; show ((n i : F) : T) = 0; rw [h]; rfl
    · right; intro h'; apply h; exact hdesc _ (by rw [map_inv₀]; exact h')
  ·
    let uA : Fin r → Desingularization.LogRegularModels.localizationAt OF MF := fun j => ⟨n j, (hv2a j).1⟩
    have huA : ∀ j, uA j ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) := fun j =>
      (isNonunitIn_iff_mem_maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) (uA j)).1 (hv2a j).2
    have hcritA : ∀ cA : Fin r → Desingularization.LogRegularModels.localizationAt OF MF, (∑ j, cA j * uA j) ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) ^ 2 →
        ∀ j, cA j ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) := by
      intro cA hcA j
      have hsq : (∑ j, (cA j : F) * n j) ∈ maximalIdealSqSet (Desingularization.LogRegularModels.localizationAt OF MF) := by
        refine ⟨∑ j, cA j * uA j, ?_, ?_⟩
        · have hmx : maximalIdealOf k (Desingularization.LogRegularModels.localizationAt OF MF) = maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) := GlobalStep.maximalIdealOf_eq_maximalIdeal _
          rw [hmx]; exact hcA
        · simp [uA]
      exact (isNonunitIn_iff_mem_maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) (cA j)).1 (hv2b (fun j => (cA j : F)) (fun j => (cA j).2) hsq j)
    let cB : Fin r → Desingularization.LogRegularModels.localizationAt Ot M := fun j => ⟨c j, hc j⟩
    have hsumB : (∑ j, cB j * algebraMap (Desingularization.LogRegularModels.localizationAt OF MF) (Desingularization.LogRegularModels.localizationAt Ot M) (uA j)) ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt Ot M) ^ 2 := by
      obtain ⟨z, hz, hze⟩ := hsum
      have hmx : maximalIdealOf k (Desingularization.LogRegularModels.localizationAt Ot M) = maximalIdeal (Desingularization.LogRegularModels.localizationAt Ot M) := GlobalStep.maximalIdealOf_eq_maximalIdeal _
      rw [hmx] at hz
      have : (∑ j, cB j * algebraMap (Desingularization.LogRegularModels.localizationAt OF MF) (Desingularization.LogRegularModels.localizationAt Ot M) (uA j)) = z := by
        apply Subtype.ext
        rw [hze]
        rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        show c j * (φ (uA j) : T) = c j * (n j : T)
        rw [hφ']; rfl
      rw [this]; exact hz
    have := coeffs_mem_maximalIdeal_of_sum_mem_sq_ascend hmm uA huA hcritA cB hsumB i
    exact (isNonunitIn_iff_mem_maximalIdeal (Desingularization.LogRegularModels.localizationAt Ot M) (cB i)).2 this
  ·
    intro δ hδ θ
    haveI : IsScalarTower k F T := IsScalarTower.of_algebraMap_eq (fun c => by
      rw [IsScalarTower.algebraMap_apply k K F, IsScalarTower.algebraMap_apply k K T]; rfl)

    let DK : Derivation k K F := (Algebra.linearMap K F).compDer (l • D)
    obtain ⟨δ'', hδ''0⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := K) (F' := F) (M := F) DK
    have hδ'' : ∀ a' : K, δ'' (algebraMap K F a') = algebraMap K F (l * D a') := fun a' => by
      have h := congrArg (fun d : Derivation k K F => d a') hδ''0
      simpa [DK, Algebra.smul_def, map_mul] using h
    have hδι : ∀ x : F, δ (ι x) = ι (δ'' x) := by
      have hu : δ.compAlgebraMap F = ((Algebra.linearMap F T).compDer δ'') := by
        apply Algebra.derivation_eq_of_compAlgebraMap_eq (R := k) (F := K) (F' := F) (M := T)
        ext a'
        have e1 : algebraMap F T (algebraMap K F a') = algebraMap K T a' := rfl
        show δ (algebraMap F T (algebraMap K F a')) = algebraMap F T (δ'' (algebraMap K F a'))
        rw [hδ'', e1, hδ]; rfl
      intro x
      have := congrArg (fun d : Derivation k F T => d x) hu
      exact this
    obtain ⟨h1, h2, h3⟩ := hv4 δ'' hδ''
    set g'' : F := ∏ j, n j ^ c0 j with hg''
    set gT : T := ∏ j, (n j : T) ^ c0 j with hgT
    have hg''T : ι g'' = gT := by rw [hg'', map_prod]; simp [map_zpow₀]; rfl
    let θT : Derivation k T T := gT⁻¹ • δ
    let θF : Derivation k F F := g''⁻¹ • δ''
    have hθ : ∀ x : F, θT (ι x) = ι (θF x) := fun x => by
      show gT⁻¹ * δ (ι x) = ι (g''⁻¹ * δ'' x)
      rw [map_mul, map_inv₀, hg''T, hδι]
    have hA1 : ∀ x ∈ Desingularization.LogRegularModels.localizationAt OF MF, θF x ∈ Desingularization.LogRegularModels.localizationAt OF MF := h1

    let O : Subalgebra k T := (Desingularization.LogRegularModels.localizationAt OF MF).map ι
    have hOmem : ∀ x ∈ Desingularization.LogRegularModels.localizationAt OF MF, ι x ∈ O := fun x hx => Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
    haveI hOn : IsNoetherianRing O :=
      isNoetherianRing_of_ringEquiv _ (Subalgebra.equivMapOfInjective (Desingularization.LogRegularModels.localizationAt OF MF) ι ι.injective).toRingEquiv
    have hyF : ∀ c : y, algebraMap K F (c : K) ∈ Desingularization.LogRegularModels.localizationAt OF MF := fun c =>
      mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra y F).2 (by
        have : IsIntegral y (algebraMap y F c) := isIntegral_algebraMap
        exact this))
    have hfrac : ∀ x : T, ∃ a ∈ Algebra.adjoin k ((O : Set T) ∪ Set.range w),
        ∃ b ∈ Algebra.adjoin k ((O : Set T) ∪ Set.range w), b ≠ 0 ∧ x = a / b := by
      have hF : ∀ z : F, ∃ a ∈ Algebra.adjoin k ((O : Set T) ∪ Set.range w),
          ∃ b ∈ Algebra.adjoin k ((O : Set T) ∪ Set.range w), b ≠ 0 ∧ (z : T) = a / b := by
        intro z
        obtain ⟨a', b', ha', hb', hb0, hab⟩ := exists_mul_eq_of_integralClosureSubalgebra y F z
        refine ⟨ι a', Algebra.subset_adjoin (Or.inl (hOmem _ (mem_localizationAt_of_mem _ _ ha'))), ι b',
          Algebra.subset_adjoin (Or.inl (hOmem _ (mem_localizationAt_of_mem _ _ hb'))), (map_ne_zero_iff ι ι.injective).2 hb0, ?_⟩
        rw [← hab, map_mul]
        have : ι b' ≠ 0 := (map_ne_zero_iff ι ι.injective).2 hb0
        field_simp; rfl
      refine fractionField_eq_top_of_base_and_generators (K := K) _ ((F : Set T) ∪ Set.range w) (fun c => hF (algebraMap K F c)) ?_ ?_
      · rintro z (hz | ⟨j, rfl⟩)
        · exact hF ⟨z, hz⟩
        · exact ⟨w j, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩), 1, Subalgebra.one_mem _, one_ne_zero, by rw [div_one]⟩
      · rw [eq_top_iff, ← hsup]
        refine sup_le (fun z hz => IntermediateField.subset_adjoin K _ (Or.inl hz)) ?_
        exact IntermediateField.adjoin_le_iff.2 fun z hz =>
          IntermediateField.subset_adjoin K _ (Or.inr hz)
    have hθO : ∀ z ∈ O, θT z ∈ O := by
      rintro _ ⟨x, hx, rfl⟩
      show θT (ι x) ∈ O
      rw [hθ]; exact hOmem _ (hA1 x hx)
    have hyw : ∀ j, ∃ c ∈ O, θT (w j) = w j * c := by
      intro j
      have hUF := hyF ⟨U j, (hU j).1⟩
      have hUiF := hyF ⟨(U j)⁻¹, (hU j).2.2⟩
      refine ⟨θT (w j ^ m) * (w j ^ m)⁻¹ * algebraMap k T ((m : k)⁻¹), ?_, ?_⟩
      · have e1 : w j ^ m = ι (algebraMap K F (U j)) := by rw [hw j]; rfl
        refine O.mul_mem (O.mul_mem ?_ ?_) (O.algebraMap_mem _)
        · rw [e1, hθ]; exact hOmem _ (hA1 _ hUF)
        · rw [e1, ← map_inv₀, ← map_inv₀]; exact hOmem _ hUiF
      · rw [derivation_apply_eq_of_pow_charZero θT m hm (w j)]; ring
    have hOE : O ≤ Desingularization.LogRegularModels.localizationAt Ot M := by
      rintro _ ⟨x, hx, rfl⟩; exact hmap x hx
    have hwE : ∀ j, w j ∈ Desingularization.LogRegularModels.localizationAt Ot M := fun j => mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra y T).2 (IsIntegral.of_pow hm (by
      rw [hw j]; exact isIntegral_algebraMap (x := (⟨U j, (hU j).1⟩ : y)))))
    have hseid := derivation_mem_of_isIntegral_seidenberg O hOn w hfrac θT hθO hyw (Desingularization.LogRegularModels.localizationAt Ot M) hOE hwE (mem_localizationAt_integralClosureSubalgebra_of_isIntegral y M)

    let fy : y →+* O :=
      { toFun := fun c => ⟨algebraMap K T (c : K), by
          have : algebraMap K T (c : K) = ι (algebraMap K F (c : K)) := rfl
          rw [this]; exact hOmem _ (hyF c)⟩
        map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp),
        map_zero' := Subtype.ext (by simp), map_add' := fun _ _ => Subtype.ext (by simp) }
    have hintO : ∀ x ∈ Ot, IsIntegral O x := by
      intro x hx
      have hx' : IsIntegral y x := (mem_integralClosureSubalgebra y T).1 hx
      have := IsIntegral.map_of_comp_eq fy (RingHom.id T) (RingHom.ext fun c => rfl) hx'
      simpa using this
    have hB1 : ∀ z ∈ Desingularization.LogRegularModels.localizationAt Ot M, θT z ∈ Desingularization.LogRegularModels.localizationAt Ot M := by
      intro z hz
      obtain ⟨a', b', hb', rfl⟩ := (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hM.isPrime).1 hz
      have ha := hseid _ (hintO _ a'.2)
      have hb := hseid _ (hintO _ b'.2)
      have hbi : (b' : T)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt Ot M := GlobalStep.inv_mem_localizationAt _ M hb'
      have hae : (a' : T) ∈ Desingularization.LogRegularModels.localizationAt Ot M := mem_localizationAt_of_mem _ _ a'.2
      rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      refine (Desingularization.LogRegularModels.localizationAt Ot M).add_mem ((Desingularization.LogRegularModels.localizationAt Ot M).mul_mem hae ?_) ((Desingularization.LogRegularModels.localizationAt Ot M).mul_mem hbi ha)
      exact (Desingularization.LogRegularModels.localizationAt Ot M).mul_mem ((Desingularization.LogRegularModels.localizationAt Ot M).neg_mem (pow_mem hbi 2)) hb
    refine ⟨hB1, fun i => ?_, ?_⟩
    · obtain ⟨c, hc, hcn⟩ := h2 i
      have hcn' : θF (n i) = n i * c := hcn
      refine ⟨ι c, hmap _ hc, ?_⟩
      show θT (ι (n i)) = ι (n i) * ι c
      rw [hθ, hcn', map_mul]
    · have h3' : IsLogCanonicalAt k (Desingularization.LogRegularModels.localizationAt OF MF) θF := h3
      exact isLogCanonicalAt_of_flat_local_map ι _ _ φ hφ' hfl hmm halg' θF θT hθ hA1 hB1 h3'

end Foliation.Curves.LocalToGlobal
