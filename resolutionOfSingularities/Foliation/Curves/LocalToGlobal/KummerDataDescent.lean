import Foliation.Curves.GlobalStep.KummerDescentStep
import Foliation.Curves.GlobalStep.KummerLocalFlatness

namespace Foliation.Curves.LocalToGlobal
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels IsLocalRing GlobalStep

universe u

set_option linter.style.haveILetI false

attribute [local instance] isScalarTower_subalgebra

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem vgDataAt_descend_intermediateField {k K T : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field T] [Algebra K T]
    [Algebra k T] [IsScalarTower k K T] [FiniteDimensional K T] [IsGalois K T] (y : Subalgebra k K)
    [IsLocalRing y] [IsNoetherianRing y] [IsIntegrallyClosed y] [IsFractionRing y K]
    (F : IntermediateField K T) {m s : ℕ} (U : Fin s → K) (w : Fin s → T) (hm : 0 < m)
    (hU : ∀ j, U j ∈ y ∧ U j ≠ 0 ∧ (U j)⁻¹ ∈ y) (hw : ∀ j, w j ^ m = algebraMap K T (U j))
    (hsup : F ⊔ IntermediateField.adjoin K (Set.range w) = ⊤)
    (D : Derivation k K K) (l fπ : K) {r : ℕ} (n : Fin r → F) (a : Fin r → ℕ) (c0 : Fin r → ℤ)
    (hVG : ∀ M : Ideal (integralClosureSubalgebra y T), M.IsMaximal →
      KummerVeryGoodDataAt D l fπ (fun i => (n i : T)) a c0 (integralClosureSubalgebra y T) M) :
    ∀ MF : Ideal (integralClosureSubalgebra y F), MF.IsMaximal → KummerVeryGoodDataAt D l fπ n a c0 (integralClosureSubalgebra y F) MF := by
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
  obtain ⟨-, ⟨u, hu0, huS, huiS, hfu⟩, hreg', hv2a, hv2b, hv4'⟩ := hVG M hM
  haveI : IsLocalRing (Desingularization.LogRegularModels.localizationAt Ot M) := hreg'.toIsLocalRing
  haveI : IsLocalRing (Desingularization.LogRegularModels.localizationAt OF MF) := Localizations.isLocalSubalgebra_iff_isLocalRing.1 (Localizations.isLocalSubalgebra_localizationAt hMF.isPrime)
  have hcorr : ∀ (x : F) (hx : x ∈ OF) (hx' : (x : T) ∈ Ot), ((⟨x, hx⟩ : OF) ∈ MF ↔ (⟨(x : T), hx'⟩ : Ot) ∈ M) := by
    intro x hx hx'
    rw [← hMc, Ideal.mem_comap]; exact Iff.rfl
  obtain ⟨φ, hφ, hloc, hfl, hmm, halg⟩ := kummerNormalizationLocallyFlatUnramified k K T y inferInstance inferInstance inferInstance inferInstance
    F m s U w hm hU hw hsup Ot OF hOt hOF M MF hM hcorr
  set ι : F →ₐ[k] T := F.val.restrictScalars k with hι
  have hφ' : ∀ z, (φ z : T) = ι (z : F) := hφ
  letI := φ.toAlgebra
  haveI : IsLocalHom φ := hloc
  haveI : IsLocalHom (algebraMap (Desingularization.LogRegularModels.localizationAt OF MF) (Desingularization.LogRegularModels.localizationAt Ot M)) := hloc
  haveI : Module.Flat (Desingularization.LogRegularModels.localizationAt OF MF) (Desingularization.LogRegularModels.localizationAt Ot M) := hfl
  have halg' := halg hloc
  haveI : IsNoetherianRing (Desingularization.LogRegularModels.localizationAt OF MF) := isNoetherianRing_of_flat ι _ _ φ hφ' hfl
  have hreg'' : IsRegularLocalRing (Desingularization.LogRegularModels.localizationAt OF MF) := isRegularLocalRing_of_flat_of_map_maximalIdeal hmm
  have hmap : ∀ x : F, x ∈ Desingularization.LogRegularModels.localizationAt OF MF → ι x ∈ Desingularization.LogRegularModels.localizationAt Ot M := fun x hx => by
    have := (φ ⟨x, hx⟩).2; rwa [hφ'] at this
  have hdesc : ∀ x : F, ι x ∈ Desingularization.LogRegularModels.localizationAt Ot M → x ∈ Desingularization.LogRegularModels.localizationAt OF MF := fun x hx => by
    obtain ⟨a', b', ha', hb', hb0, hab⟩ := exists_mul_eq_of_integralClosureSubalgebra y F x
    exact mem_of_flat_of_map_mem ι _ _ φ hφ' hfl (mem_localizationAt_of_mem _ _ ha') (mem_localizationAt_of_mem _ _ hb') hb0 hab hx
  have hιn : ∀ i, ι (n i) = (n i : T) := fun _ => rfl
  have hn0 : ∀ i, (n i : T) ≠ 0 := by
    intro i h0
    have hsq : (∑ j, (fun j => if j = i then (1 : T) else 0) j * (n j : T)) ∈ maximalIdealSqSet (Desingularization.LogRegularModels.localizationAt Ot M) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, h0]
      exact ⟨0, Ideal.zero_mem _, by simp⟩
    have := hv2b (fun j => if j = i then (1 : T) else 0)
      (fun j => by split_ifs; exacts [(Desingularization.LogRegularModels.localizationAt Ot M).one_mem, (Desingularization.LogRegularModels.localizationAt Ot M).zero_mem]) hsq i
    have h1 : IsNonunitIn ((Desingularization.LogRegularModels.localizationAt Ot M : Subalgebra k T) : Set T) (1 : T) := by simpa using this
    rcases h1 with h | h
    · exact one_ne_zero h
    · exact h (by rw [inv_one]; exact (Desingularization.LogRegularModels.localizationAt Ot M).one_mem)
  have hnF0 : ∀ i, n i ≠ 0 := fun i h => hn0 i (by rw [h]; rfl)

  set N'' : F := ∏ j, n j ^ a j with hN''
  have hN''L : ι N'' = ∏ j, (n j : T) ^ a j := by rw [hN'', map_prod]; simp [map_pow]; rfl
  have hN0 : N'' ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hnF0 j)
  set u'' : F := algebraMap K F fπ * N''⁻¹ with hu''
  have hu''L : ι u'' = u := by
    have e1 : ι (algebraMap K F fπ) = algebraMap K T fπ := rfl
    rw [hu'', map_mul, map_inv₀, e1, hN''L, hfu]
    have hA : (∏ j, (n j : T) ^ a j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hn0 _)
    field_simp
  refine ⟨hMF, ⟨u'', ?_, hdesc _ (by rw [hu''L]; exact huS), hdesc _ (by rw [map_inv₀, hu''L]; exact huiS),
    by rw [hu'', mul_assoc, inv_mul_cancel₀ hN0, mul_one]⟩, hreg'', fun j => ?_, fun c'' hc'' hsq j => ?_, ?_⟩
  · intro h; have := congrArg ι h; rw [hu''L, map_zero] at this; exact hu0 this
  ·
    refine ⟨hdesc _ (hv2a j).1, ?_⟩
    rcases (hv2a j).2 with h' | h'
    · exact absurd h' (hn0 j)
    · refine Or.inr fun h => h' ?_
      have := hmap _ h; rwa [map_inv₀] at this
  ·
    let c : Fin r → T := fun i => ι (c'' i)
    have hc : ∀ i, c i ∈ Desingularization.LogRegularModels.localizationAt Ot M := fun i => hmap _ (hc'' i)
    have hsum : ∑ i, c i * (n i : T) = ι (∑ j, c'' j * n j) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; rfl
    have hsq' : ∑ i, c i * (n i : T) ∈ maximalIdealSqSet (Desingularization.LogRegularModels.localizationAt Ot M) := by
      rw [hsum]
      obtain ⟨z, hz, hze⟩ := hsq
      refine ⟨φ z, ?_, by rw [hφ', hze]⟩
      have hmax1 : maximalIdealOf k (Desingularization.LogRegularModels.localizationAt OF MF) = maximalIdeal (Desingularization.LogRegularModels.localizationAt OF MF) := GlobalStep.maximalIdealOf_eq_maximalIdeal _
      have hmax2 : maximalIdealOf k (Desingularization.LogRegularModels.localizationAt Ot M) = maximalIdeal (Desingularization.LogRegularModels.localizationAt Ot M) := GlobalStep.maximalIdealOf_eq_maximalIdeal _
      rw [hmax1] at hz
      rw [hmax2, ← hmm, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hz
    have h := hv2b c hc hsq' j
    rcases h with h | h
    · left; exact (map_eq_zero_iff ι ι.injective).1 h
    · right; intro h'; apply h; have := hmap _ h'; rwa [map_inv₀] at this
  ·
    intro δ'' hδ''
    haveI : IsScalarTower k F T := IsScalarTower.of_algebraMap_eq (fun c => by
      rw [IsScalarTower.algebraMap_apply k K F, IsScalarTower.algebraMap_apply k K T]; rfl)
    let D0 : Derivation k F T := (Algebra.linearMap F T).compDer δ''
    obtain ⟨δ, hδ0⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := F) (F' := T) (M := T) D0
    have hδι : ∀ x : F, δ (ι x) = ι (δ'' x) := fun x => by
      have h := congrArg (fun d : Derivation k F T => d x) hδ0
      simp [D0] at h
      exact h
    have hδ : ∀ a' : K, δ (algebraMap K T a') = algebraMap K T (l * D a') := fun a' => by
      have e1 : algebraMap K T a' = ι (algebraMap K F a') := rfl
      rw [e1, hδι, hδ'']; rfl
    obtain ⟨h1, h2, h3⟩ := hv4' δ hδ
    set g'' : F := ∏ j, n j ^ c0 j with hg''
    set gL : T := ∏ j, (n j : T) ^ c0 j with hgL
    have hg''L : ι g'' = gL := by rw [hg'', map_prod]; simp [map_zpow₀]; rfl
    let θ1 : Derivation k T T := gL⁻¹ • δ
    let θF : Derivation k F F := g''⁻¹ • δ''
    have hθ : ∀ x : F, θ1 (ι x) = ι (θF x) := fun x => by
      show gL⁻¹ * δ (ι x) = ι (g''⁻¹ * δ'' x)
      rw [map_mul, map_inv₀, hg''L, hδι]
    have hB1 : ∀ x ∈ Desingularization.LogRegularModels.localizationAt Ot M, θ1 x ∈ Desingularization.LogRegularModels.localizationAt Ot M := h1
    have hA1 : ∀ x ∈ Desingularization.LogRegularModels.localizationAt OF MF, θF x ∈ Desingularization.LogRegularModels.localizationAt OF MF := fun x hx =>
      hdesc _ (by rw [← hθ]; exact hB1 _ (hmap _ hx))
    refine ⟨hA1, fun j => ?_, ?_⟩
    · refine ⟨θF (n j) / n j, hdesc _ ?_, ?_⟩
      · obtain ⟨c, hc, hcn⟩ := h2 j
        have hcn' : θ1 (n j : T) = (n j : T) * c := hcn
        rw [map_div₀, ← hθ]
        show θ1 (n j : T) / (n j : T) ∈ Desingularization.LogRegularModels.localizationAt Ot M
        rw [hcn', show (n j : T) * c / (n j : T) = c by field_simp [hn0 j]]
        exact hc
      · show θF (n j) = n j * (θF (n j) / n j)
        field_simp [hnF0 j]
    · have hg1 : IsLogCanonicalAt k (Desingularization.LogRegularModels.localizationAt Ot M) θ1 := h3
      exact isLogCanonicalAt_of_flat_unramified ι _ _ φ hφ' hfl hmm halg' θF θ1 hθ hA1 hB1 hg1

end Foliation.Curves.LocalToGlobal
