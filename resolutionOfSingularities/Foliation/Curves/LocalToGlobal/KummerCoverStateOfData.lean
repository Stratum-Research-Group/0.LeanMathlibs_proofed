import Foliation.Curves.LocalToGlobal.KummerInertiaKernelLattice
import Foliation.Curves.GlobalStep.LcLocusClosed
import Foliation.Curves.LocalToGlobal.KummerFieldData

universe u

namespace Foliation.Curves.LocalToGlobal

open Polynomial LocalToGlobal Statement.CompleteModels GlobalStep IsLocalRing Desingularization.LogRegularModels Compat.Torification

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Polynomial LocalToGlobal Statement.CompleteModels GlobalStep IsLocalRing Desingularization.LogRegularModels Compat.Torification

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

set_option maxHeartbeats 1000000 in

theorem nonempty_kummerCoverData_of_isRegularLocalRing (D : Derivation k K K) (y R₀ : Subalgebra k K) [IsLocalRing y] [IsIntegrallyClosed y]
    (hfrac : ∀ x : K, ∃ a ∈ y, ∃ b ∈ y, b ≠ 0 ∧ x = a / b) (hyR : y = R₀) (hreg : IsRegularLocalRing R₀)
    (l fπ : K) (hl : ∀ a ∈ R₀, l * D a ∈ R₀) (hgood : IsLogCanonicalAt k R₀ (fun a => l * D a))
    (hf : fπ ∈ y) (hf0 : fπ ≠ 0) (hf' : fπ⁻¹ ∈ y) : Nonempty (KummerCoverData k K y D l fπ K) := by
  classical
  haveI : IsFractionRing y K := isFractionRing_of_forall_eq_div y hfrac

  have hOtv : ∀ x : K, x ∈ normalizationInExtension (L := K) y ↔ x ∈ y := by
    intro x
    rw [mem_normalizationInExtension_iff, ← isIntegral_subalgebra_iff_isIntegralOverSubalgebra y (L := K) (fun c => rfl) x]
    constructor
    · intro h
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
      rw [← hz]; exact z.2
    · intro h
      exact (isIntegral_algebraMap (R := y) (A := K) (x := ⟨x, h⟩))
  let eY : normalizationInExtension (L := K) y ≃+* y :=
    { toFun := fun x => ⟨x.1, (hOtv x.1).1 x.2⟩
      invFun := fun x => ⟨x.1, (hOtv x.1).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  haveI : IsLocalRing (normalizationInExtension (L := K) y) := eY.symm.isLocalRing
  let M0 := maximalIdeal (normalizationInExtension (L := K) y)
  have hM0 : M0.IsMaximal := maximalIdeal.isMaximal _
  let S := Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := K) y) M0
  have hS : ∀ x : K, x ∈ S ↔ x ∈ R₀ := by
    intro x
    rw [← hyR]
    have h1 : x ∈ S ↔ x ∈ (S : Set K) := Iff.rfl
    rw [h1, coe_localizationAt_eq_fractions]
    constructor
    · rintro ⟨a, b, hb, rfl⟩
      have hbu : IsUnit b := by
        by_contra h; exact hb ((mem_maximalIdeal _).2 h)
      obtain ⟨⟨b', c', hbc, hcb⟩, rfl⟩ := hbu
      have hc : (c' : K) = (b' : K)⁻¹ :=
        eq_inv_of_mul_eq_one_right (congrArg Subtype.val hbc)
      rw [div_eq_mul_inv, ← hc]
      exact (hOtv _).1 ((normalizationInExtension (L := K) y).mul_mem a.2 c'.2)
    · intro hx
      refine ⟨⟨x, (hOtv x).2 hx⟩, 1, fun h => hM0.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  have hSR : S = R₀ := SetLike.ext hS
  have hregS : IsRegularLocalRing S := by rw [hSR]; exact hreg
  let n : Fin 0 → K := fun i => i.elim0
  have hn0 : ∀ i, n i ≠ 0 := fun i => i.elim0
  have hVD : KummerVeryGoodDataAt D l fπ n (fun i => i.elim0) (fun i => i.elim0) (normalizationInExtension (L := K) y) M0 := by
    refine ⟨hM0, ⟨fπ, hf0, (hS fπ).2 (hyR ▸ hf), (hS _).2 (hyR ▸ hf'), by simp⟩, hregS,
      fun i => i.elim0, fun c _ _ i => i.elim0, ?_⟩
    intro δ hδ
    have hδ' : ∀ x, δ x = l * D x := fun x => hδ x
    have hθ : (fun x => (∏ i, n i ^ (fun i : Fin 0 => (i.elim0 : ℤ)) i)⁻¹ * δ x) = fun x => l * D x := by
      funext x; simp [hδ']
    refine ⟨fun s hs => ?_, fun i => i.elim0, ?_⟩
    · show (∏ i, n i ^ (fun i : Fin 0 => (i.elim0 : ℤ)) i)⁻¹ * δ s ∈ S
      apply (hS _).2
      simp only [Finset.univ_eq_empty, Finset.prod_empty, inv_one, one_mul, hδ']
      exact hl s ((hS s).1 hs)
    · show IsLogCanonicalAt k S (fun x => (∏ i, n i ^ (fun i : Fin 0 => (i.elim0 : ℤ)) i)⁻¹ * δ x)
      rw [hθ, hSR]; exact hgood
  have hfinI : Finite (⊤ : Subgroup (K ≃ₐ[K] K)) := by
    haveI : Subsingleton (K ≃ₐ[K] K) := ⟨fun σ τ => AlgEquiv.ext fun x => by
      rw [show x = algebraMap K K x from rfl, AlgEquiv.commutes, AlgEquiv.commutes]⟩
    infer_instance
  exact kummerCoverData_of_maximalIdeal_data D y l fπ le_rfl n (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) hn0 1
    IsPrimitiveRoot.one (by
      rw [eq_top_iff]; intro x _
      exact IntermediateField.algebraMap_mem _ x) M0 hM0 (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) hVD ⊤ hfinI (fun σ _ x z hxz => by
      have e : z = x := Subtype.ext (by rw [hxz]; exact AlgEquiv.commutes σ (x : K))
      rw [e, sub_self]; exact M0.zero_mem)
    (fun b => by
      constructor
      · intro _ σ _
        simp [kummerCharacter]
      · intro _
        exact ⟨1, by simp [kummerMonomial]⟩)

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Polynomial LocalToGlobal Statement.CompleteModels GlobalStep IsLocalRing Desingularization.LogRegularModels Compat.Torification Algebra

set_option maxHeartbeats 2000000 in

theorem existsPostGluingState_of_unitStability_and_ramification (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) (hUE : ModelPointEqOnLcLocus.{u}) (hS : InertiaRestrictionSurjective.{u})
    (hRad : EssEtaleOverReducedIsReduced.{u}) (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : UnramifiedIffLeInertiaField.{u}) :
    ExistsPostGluingState.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hXs W hWm hW β hβ hcos w hw hVG A₀ fπ l hA hAW hcen hwR hf hf0 hpull hgen
  classical
  have hwR' := hwR
  obtain ⟨p, hp, hyR⟩ := hwR'
  haveI := hp
  haveI : IsNoetherianRing w.R := by rw [hyR]; exact isNoetherianRing_localizationAt A₀ hA p
  haveI : IsIntegrallyClosed w.R := by rw [hyR]; exact isIntegrallyClosed_localizationAt A₀ hA p
  haveI : IsLocalRing w.R := pt_isLocalRing w
  have hA0y : ∀ a ∈ A₀, a ∈ w.R := fun a ha => by rw [hyR]; exact le_localizationAt A₀ p ha
  have hfrac : ∀ x : K, ∃ a ∈ w.R, ∃ b ∈ w.R, b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hA.2.1 x
    exact ⟨a, hA0y a ha, b, hA0y b hb, hb0, hx⟩
  obtain ⟨-, R₀, hR₀, hdom, hcase⟩ := hVG
  have hlgen : IsLocalGeneratorAt k D R₀ l := hgen w.R hwR R₀ hR₀ hdom
  rcases hcase with hlc | ⟨l', hl', fπ', hfπ'0, hpull', r, m, G, hr, hm, hG, L, iF, iKL, ikL, iT, n, ζ, hn, hζ,
      hgenL, a, c0, ha, hpkg⟩
  ·
    have hy : w.R = R₀ := hUE k K D hD sX AX hXc hXs W hWm w.R (hAW hwR) R₀ hR₀ hdom hlc
    obtain ⟨hXv, hpi, hZ3, -⟩ := singularLocusClosedByIdeal k K D hD sX AX hXc hXs
    have h1 : (1 : K) ∈ nonGoodLocusIdeal D (spaceOfAffineCharts AX) R₀ := by
      by_contra h; exact ((hZ3 R₀ hR₀).2 h) hlc
    have h1' : (1 : K) ∈ pullback (spaceOfAffineCharts AX) (nonGoodLocusIdeal D (spaceOfAffineCharts AX)) w.R :=
      Submodule.subset_span ⟨R₀, hR₀, hdom, h1⟩
    rw [hpull w.R hwR] at h1'
    obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1 h1'
    simp only [Subalgebra.smul_def, smul_eq_mul] at he
    have hfinv : fπ⁻¹ = e := by rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hf0]; exact he
    obtain ⟨l0, hl0, hgood0⟩ := hlc
    obtain ⟨c, hc, hc0, hc', hlc'⟩ := isLocalGeneratorAt_eq_unit_mul D R₀ hlgen hl0
    have hgood : IsLogCanonicalAt k R₀ (fun a => l * D a) := by
      let θ : Derivation k K K := l0 • D
      have hθ : ∀ a ∈ R₀, θ a ∈ R₀ := fun a ha => hl0.1 a ha
      have key := unitMulDerivationLogCanonicalIff k K R₀ (hXs R₀ hR₀).toIsLocalRing θ hθ c hc0 hc hc'
      have e1 : (fun a => l * D a) = fun a => c * θ a := by
        funext a; rw [hlc']; show c * l0 * D a = c * (l0 * D a); ring
      rw [e1]
      exact key.2 hgood0
    refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
      nonempty_kummerCoverData_of_isRegularLocalRing D w.R R₀ hfrac hy (hXs R₀ hR₀) l fπ hlgen.1 hgood (hA0y fπ hf) hf0 (by rw [hfinv]; exact e.2)⟩
  ·
    obtain ⟨c, hc, hc0, hc', hlc⟩ := isLocalGeneratorAt_eq_unit_mul D R₀ hlgen hl'
    obtain ⟨d, hd, hd0, hd', hfd⟩ := eq_unit_mul_of_spanIn_singleton_eq w.R hf0 ((hpull w.R hwR).symm.trans hpull')
    have hcy : c ∈ w.R := hdom.1 hc
    have hcy' : c⁻¹ ∈ w.R := hdom.1 hc'
    have hVL : ∀ (Ot : Subalgebra k L), (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ w.R) ∧
        p.eval₂ (algebraMap K L) x = 0} → ∀ M : Ideal Ot, M.IsMaximal → KummerVeryGoodDataAt D l fπ n a c0 Ot M := by
      intro Ot hOt M hM
      obtain ⟨⟨u, hu0, hu, hu', hfu⟩, hloc⟩ := hpkg Ot hOt
      obtain ⟨hreg, hnS, hrsp, hv4⟩ := hloc M hM
      have hle : ∀ z, z ∈ Ot → z ∈ Desingularization.LogRegularModels.localizationAt Ot M := fun z hz => le_localizationAt Ot M hz
      have hmemK : ∀ z ∈ w.R, algebraMap K L z ∈ Desingularization.LogRegularModels.localizationAt Ot M := fun z hz => hle _ (by
        have : algebraMap K L z ∈ (Ot : Set L) := by rw [hOt]; exact isIntegralOverSubalgebra_algebraMap w.R hz
        exact this)
      exact vgDataAt_of_unit_mul D n a c0 Ot M c d hc0 hd0 (hmemK c hcy) (hmemK _ hcy') (hmemK d hd) (hmemK _ hd')
        hlc hfd ⟨hM, ⟨u, hu0, hle u hu, hle _ hu', hfu⟩, hreg, hnS, hrsp, hv4⟩
    obtain ⟨M0, hM0⟩ := Ideal.exists_maximal (normalizationInExtension (L := L) w.R)
    obtain ⟨-, -, hreg, hnS, hrsp, -⟩ := hVL (normalizationInExtension (L := L) w.R) (coe_normalizationInExtension w.R) M0 hM0
    have hn0 : ∀ i, n i ≠ 0 := by
      intro i hi
      have h := hrsp (fun j => if j = i then 1 else 0) (fun j => by
        split_ifs
        · exact (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) w.R) M0).one_mem
        · exact (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) w.R) M0).zero_mem) (by
          have e : (∑ j, (if j = i then (1 : L) else 0) * n j) = 0 := by
            rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj, zero_mul])
              (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, one_mul, hi]
          rw [e]; exact ⟨0, Ideal.zero_mem _, rfl⟩) i
      rw [if_pos rfl] at h
      rcases h with h | h
      · exact one_ne_zero h
      · exact h (by rw [inv_one]; exact (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) w.R) M0).one_mem)
    obtain ⟨A, Q, hQA, f, υ, hf0', hυ, hfυ, hMI⟩ := Foliation.Curves.LocalToGlobal.exists_inertiaKernelBasis_and_prod_zpow_eq_unit_mul hRad hE29 hE30 w.R hfrac hm G hG L n ζ hn hn0 hζ
      hgenL M0 hM0 hreg hnS hrsp
    exact kummerCoverData_of_newKummerRoots hVU hS D w.R l fπ hfrac hr hm G hG a c0 ha L n ζ hn hn0 hζ hgenL hVL M0 hM0 A Q hQA f υ hf0'
      hυ hfυ hMI

end Foliation.Curves.LocalToGlobal
