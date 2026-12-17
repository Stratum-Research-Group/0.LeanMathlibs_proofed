import Foliation.AllRanks.Local.GradedData.KummerStatements
import Foliation.Curves.LocalToGlobal.FlatLocalAscent
import Foliation.Curves.GlobalStep.SeidenbergIntegralClosure
import Foliation.Curves.GlobalStep.RootExtensionIntegralClosure
import Foliation.Curves.GlobalStep.KummerDescentStep
import Foliation.Curves.GlobalStep.KummerLocalFlatness

namespace Foliation.AllRanks.Local.GradedData
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels IsLocalRing Curves.GlobalStep Curves.LocalToGlobal GradedData

universe u

set_option linter.style.haveILetI false

attribute [local instance] isScalarTower_subalgebra

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem partOfRegularParametersAt_ascend_kummerTower {k K T : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field T] [Algebra K T]
    [Algebra k T] [IsScalarTower k K T] [FiniteDimensional K T] [IsGalois K T] (y : Subalgebra k K)
    [IsLocalRing y] [IsNoetherianRing y] [IsIntegrallyClosed y] [IsFractionRing y K]
    (F : IntermediateField K T) {m s : ℕ} (U : Fin s → K) (w : Fin s → T) (hm : 0 < m)
    (hU : ∀ j, U j ∈ y ∧ U j ≠ 0 ∧ (U j)⁻¹ ∈ y) (hw : ∀ j, w j ^ m = algebraMap K T (U j))
    (hsup : F ⊔ IntermediateField.adjoin K (Set.range w) = ⊤)
    {r : ℕ} (n : Fin r → F)
    (hVG : ∀ MF : Ideal (integralClosureSubalgebra y F), MF.IsMaximal → PartOfRegularParametersAt n (integralClosureSubalgebra y F) MF) :
    ∀ M : Ideal (integralClosureSubalgebra y T), M.IsMaximal →
      PartOfRegularParametersAt (fun i => (n i : T)) (integralClosureSubalgebra y T) M := by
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
  obtain ⟨-, hregF, hv2a, hv2b⟩ := hVG MF hMF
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
  refine ⟨hM, hregT, fun i => ?_, fun c hc hsum i => ?_⟩
  ·
    refine ⟨hmap _ (hv2a i).1, ?_⟩
    rcases (hv2a i).2 with h | h
    · left; show ((n i : F) : T) = 0; rw [h]; rfl
    · right; intro h'; apply h; exact hdesc _ (by rw [map_inv₀]; exact h')
  ·
    let uA : Fin r → Desingularization.LogRegularModels.localizationAt OF MF := fun j => ⟨n j, (hv2a j).1⟩
    have huA : ∀ j, uA j ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) := fun j =>
      (Curves.GlobalStep.isNonunitIn_iff_mem_maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) (uA j)).1 (hv2a j).2
    have hcritA : ∀ cA : Fin r → Desingularization.LogRegularModels.localizationAt OF MF, (∑ j, cA j * uA j) ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) ^ 2 →
        ∀ j, cA j ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) := by
      intro cA hcA j
      have hsq : (∑ j, (cA j : F) * n j) ∈ maximalIdealSqSet (Desingularization.LogRegularModels.localizationAt OF MF) := by
        refine ⟨∑ j, cA j * uA j, ?_, ?_⟩
        · have hmx : maximalIdealOf k (Desingularization.LogRegularModels.localizationAt OF MF) = maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) := Curves.GlobalStep.maximalIdealOf_eq_maximalIdeal _
          rw [hmx]; exact hcA
        · simp [uA]
      exact (Curves.GlobalStep.isNonunitIn_iff_mem_maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) (cA j)).1 (hv2b (fun j => (cA j : F)) (fun j => (cA j).2) hsq j)
    let cB : Fin r → Desingularization.LogRegularModels.localizationAt Ot M := fun j => ⟨c j, hc j⟩
    have hsumB : (∑ j, cB j * algebraMap (Desingularization.LogRegularModels.localizationAt OF MF) (Desingularization.LogRegularModels.localizationAt Ot M) (uA j)) ∈ maximalIdeal (Desingularization.LogRegularModels.localizationAt Ot M) ^ 2 := by
      obtain ⟨z, hz, hze⟩ := hsum
      have hmx : maximalIdealOf k (Desingularization.LogRegularModels.localizationAt Ot M) = maximalIdeal (Desingularization.LogRegularModels.localizationAt Ot M) := Curves.GlobalStep.maximalIdealOf_eq_maximalIdeal _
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
    exact (Curves.GlobalStep.isNonunitIn_iff_mem_maximalIdeal (Desingularization.LogRegularModels.localizationAt Ot M) (cB i)).2 this

end Foliation.AllRanks.Local.GradedData

namespace Foliation.AllRanks.Local.GradedData
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels IsLocalRing Curves.GlobalStep GradedData

universe u

set_option linter.style.haveILetI false

attribute [local instance] isScalarTower_subalgebra

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem partOfRegularParametersAt_descend_kummerTower {k K T : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field T] [Algebra K T]
    [Algebra k T] [IsScalarTower k K T] [FiniteDimensional K T] [IsGalois K T] (y : Subalgebra k K)
    [IsLocalRing y] [IsNoetherianRing y] [IsIntegrallyClosed y] [IsFractionRing y K]
    (F : IntermediateField K T) {m s : ℕ} (U : Fin s → K) (w : Fin s → T) (hm : 0 < m)
    (hU : ∀ j, U j ∈ y ∧ U j ≠ 0 ∧ (U j)⁻¹ ∈ y) (hw : ∀ j, w j ^ m = algebraMap K T (U j))
    (hsup : F ⊔ IntermediateField.adjoin K (Set.range w) = ⊤)
    {r : ℕ} (n : Fin r → F)
    (hVG : ∀ M : Ideal (integralClosureSubalgebra y T), M.IsMaximal →
      PartOfRegularParametersAt (fun i => (n i : T)) (integralClosureSubalgebra y T) M) :
    ∀ MF : Ideal (integralClosureSubalgebra y F), MF.IsMaximal → PartOfRegularParametersAt n (integralClosureSubalgebra y F) MF := by
  classical
  have := perfectBaseField_of_charZero' k
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : CharZero T := charZero_of_injective_algebraMap (algebraMap k T).injective
  set Ot : Subalgebra k T := integralClosureSubalgebra y T with hOtdef
  have hOt : (Ot : Set T) = integralClosureSet (L := T) y := coe_integralClosureSubalgebra y T
  set OF : Subalgebra k F := integralClosureSubalgebra y F with hOFdef
  have hOF : (OF : Set F) = integralClosureSet (L := F) y := coe_integralClosureSubalgebra y F
  intro MF hMF
  let incl : OF →+* Ot :=
    { toFun := fun x => ⟨((x : F) : T), (mem_integralClosureSubalgebra_coe_iff y F (x : F)).2 x.2⟩
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl, map_zero' := Subtype.ext rfl,
      map_add' := fun _ _ => Subtype.ext rfl }

  letI iFT : Algebra OF Ot := incl.toAlgebra
  letI iyF : Algebra y OF := (baseToIntegralClosure y OF hOF).toAlgebra
  letI iyT : Algebra y Ot := (baseToIntegralClosure y Ot hOt).toAlgebra
  haveI : IsScalarTower y OF Ot := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  haveI : Algebra.IsIntegral y Ot := algebra_isIntegral_baseToIntegralClosure y Ot hOt
  haveI : Algebra.IsIntegral OF Ot := Algebra.IsIntegral.tower_top y
  have hker : RingHom.ker (algebraMap OF Ot) ≤ MF := by
    intro x hx
    have h2 : ((x : F) : T) = 0 := congrArg (fun z : Ot => (z : T)) ((RingHom.mem_ker).1 hx)
    have : x = 0 := Subtype.ext (Subtype.ext h2)
    rw [this]; exact MF.zero_mem
  haveI := hMF
  obtain ⟨M, hM, hMc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (P_max := hMF) MF hker
  haveI := hM.isPrime
  haveI := hMF.isPrime
  obtain ⟨-, hreg', hv2a, hv2b⟩ := hVG M hM
  haveI : IsLocalRing (localizationAt Ot M) := hreg'.toIsLocalRing
  haveI : IsLocalRing (localizationAt OF MF) := Localizations.isLocalSubalgebra_iff_isLocalRing.1 (Localizations.isLocalSubalgebra_localizationAt hMF.isPrime)
  have hcorr : ∀ (x : F) (hx : x ∈ OF) (hx' : (x : T) ∈ Ot), ((⟨x, hx⟩ : OF) ∈ MF ↔ (⟨(x : T), hx'⟩ : Ot) ∈ M) := by
    intro x hx hx'
    rw [← hMc, Ideal.mem_comap]; exact Iff.rfl
  obtain ⟨φ, hφ, hloc, hfl, hmm, halg⟩ := kummerNormalizationLocallyFlatUnramified k K T y inferInstance inferInstance inferInstance inferInstance
    F m s U w hm hU hw hsup Ot OF hOt hOF M MF hM hcorr
  set ι : F →ₐ[k] T := F.val.restrictScalars k with hι
  have hφ' : ∀ z, (φ z : T) = ι (z : F) := hφ
  letI := φ.toAlgebra
  haveI : IsLocalHom φ := hloc
  haveI : IsLocalHom (algebraMap (localizationAt OF MF) (localizationAt Ot M)) := hloc
  haveI : Module.Flat (localizationAt OF MF) (localizationAt Ot M) := hfl
  have halg' := halg hloc
  haveI : IsNoetherianRing (localizationAt OF MF) := isNoetherianRing_of_flat ι _ _ φ hφ' hfl
  have hreg'' : IsRegularLocalRing (localizationAt OF MF) := isRegularLocalRing_of_flat_of_map_maximalIdeal hmm
  have hmap : ∀ x : F, x ∈ localizationAt OF MF → ι x ∈ localizationAt Ot M := fun x hx => by
    have := (φ ⟨x, hx⟩).2; rwa [hφ'] at this
  have hdesc : ∀ x : F, ι x ∈ localizationAt Ot M → x ∈ localizationAt OF MF := fun x hx => by
    obtain ⟨a', b', ha', hb', hb0, hab⟩ := exists_mul_eq_of_integralClosureSubalgebra y F x
    exact mem_of_flat_of_map_mem ι _ _ φ hφ' hfl (mem_localizationAt_of_mem _ _ ha') (mem_localizationAt_of_mem _ _ hb') hb0 hab hx
  have hιn : ∀ i, ι (n i) = (n i : T) := fun _ => rfl
  have hn0 : ∀ i, (n i : T) ≠ 0 := by
    intro i h0
    have hsq : (∑ j, (fun j => if j = i then (1 : T) else 0) j * (n j : T)) ∈ maximalIdealSqSet (localizationAt Ot M) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, h0]
      exact ⟨0, Ideal.zero_mem _, by simp⟩
    have := hv2b (fun j => if j = i then (1 : T) else 0)
      (fun j => by split_ifs; exacts [(localizationAt Ot M).one_mem, (localizationAt Ot M).zero_mem]) hsq i
    have h1 : IsNonunitIn ((localizationAt Ot M : Subalgebra k T) : Set T) (1 : T) := by simpa using this
    rcases h1 with h | h
    · exact one_ne_zero h
    · exact h (by rw [inv_one]; exact (localizationAt Ot M).one_mem)
  have hnF0 : ∀ i, n i ≠ 0 := fun i h => hn0 i (by rw [h]; rfl)
  refine ⟨hMF, hreg'', fun j => ?_, fun c'' hc'' hsq j => ?_⟩
  ·
    refine ⟨hdesc _ (hv2a j).1, ?_⟩
    rcases (hv2a j).2 with h' | h'
    · exact absurd h' (hn0 j)
    · refine Or.inr fun h => h' ?_
      have := hmap _ h; rwa [map_inv₀] at this
  ·
    let c : Fin r → T := fun i => ι (c'' i)
    have hc : ∀ i, c i ∈ localizationAt Ot M := fun i => hmap _ (hc'' i)
    have hsum : ∑ i, c i * (n i : T) = ι (∑ j, c'' j * n j) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; rfl
    have hsq' : ∑ i, c i * (n i : T) ∈ maximalIdealSqSet (localizationAt Ot M) := by
      rw [hsum]
      obtain ⟨z, hz, hze⟩ := hsq
      refine ⟨φ z, ?_, by rw [hφ', hze]⟩
      have hmax1 : maximalIdealOf k (localizationAt OF MF) = maximalIdeal (localizationAt OF MF) := Curves.GlobalStep.maximalIdealOf_eq_maximalIdeal _
      have hmax2 : maximalIdealOf k (localizationAt Ot M) = maximalIdeal (localizationAt Ot M) := Curves.GlobalStep.maximalIdealOf_eq_maximalIdeal _
      rw [hmax1] at hz
      rw [hmax2, ← hmm, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hz
    have h := hv2b c hc hsq' j
    rcases h with h | h
    · left; exact (map_eq_zero_iff ι ι.injective).1 h
    · right; intro h'; apply h; have := hmap _ h'; rwa [map_inv₀] at this

end Foliation.AllRanks.Local.GradedData
