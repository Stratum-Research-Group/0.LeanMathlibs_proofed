import Foliation.AllRanks.Local.Slicing.LogDerivationLiftDescent
import Foliation.AllRanks.Local.Slicing.SliceFoliationRankParts
import Foliation.AllRanks.Local.Slicing.DerivationRestrictSlice
import Foliation.AllRanks.Local.Slicing.AdjointDerivationLemmas
import Foliation.AllRanks.Local.Slicing.BaseEssFiniteType
import Foliation.AllRanks.Local.Slicing.GradedLogDerivations
import Foliation.AllRanks.Local.Slicing.SliceRegularity
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.AllRanks.Local.Slicing.DerivationsFractionField

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {n ρ : ℕ}

def sharpLattice : Submodule (scaledBoundaryNormalization P.chart P.boundaryScale) (Derivation k E E) where
  carrier := {θ | IsLogDerivation (scaledBoundaryNormalization P.chart P.boundaryScale) (scaledBoundary P.chart P.boundaryScale) θ}
  add_mem' := fun {a b} ha hb => ⟨fun s hs => (scaledBoundaryNormalization P.chart P.boundaryScale).add_mem (ha.1 s hs) (hb.1 s hs), fun i => by
    obtain ⟨w, hw, e⟩ := ha.2 i
    obtain ⟨w', hw', e'⟩ := hb.2 i
    exact ⟨w + w', add_mem hw hw', by rw [Derivation.add_apply, e, e', mul_add]⟩⟩
  zero_mem' := ⟨fun _ _ => (scaledBoundaryNormalization P.chart P.boundaryScale).zero_mem, fun _ => ⟨0, zero_mem _, by simp⟩⟩
  smul_mem' := fun c _ h => isLogDerivation_smul c.2 h

theorem exists_div_scaledBoundaryNormalization_of_mem_K (hP : P.IsAdmissible n ρ) : ∀ x ∈ D.K, ∃ a ∈ scaledBoundaryNormalization P.chart P.boundaryScale, ∃ b ∈ scaledBoundaryNormalization P.chart P.boundaryScale, b ≠ 0 ∧ x = a / b :=
  fun x hx => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hP.1.satisfiesConditionsWithoutDensity.K_eq_fractions x hx
    exact ⟨a, mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P (mem_chartIntersectBase_of_mem_A P hP ha), b, mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P (mem_chartIntersectBase_of_mem_A P hP hb), hb0, rfl⟩

theorem exists_common_den {F : Type u} [Field F] [Algebra k F] (S : Subalgebra k F) {ι : Type*} [Fintype ι] (x : ι → F)
    (hx : ∀ i, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x i = a / b) : ∃ s ∈ S, s ≠ 0 ∧ ∀ i, s * x i ∈ S := by
  classical
  choose a ha b hb hb0 he using hx
  refine ⟨∏ i, b i, S.prod_mem fun i _ => hb i, Finset.prod_ne_zero_iff.2 fun i _ => hb0 i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), he i, mul_assoc, mul_div_cancel₀ _ (hb0 i)]
  exact S.mul_mem (S.prod_mem fun j _ => hb j) (ha i)

theorem exists_functionals_sharpLattice (hP : P.IsAdmissible n ρ) : ∃ (t : Finset E) (lam : Derivation k E E →ₗ[E] (t → E)),
    (∀ θ ∈ extendedFoliation D.K D.F, lam θ = 0) ∧ (∀ θ, lam θ = 0 → θ ∈ extendedFoliation D.K D.F) ∧
      ∀ θ ∈ sharpLattice P, ∀ q, lam θ q ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
  classical
  have hv := hP.1.satisfiesConditionsWithoutDensity
  haveI := hv.isAlgebraic
  obtain ⟨θs, hFE, hK, hspan, f, hfA, Mi, hMi, hrec⟩ := exists_degreeZero_frame_extendedFoliation P hP
  obtain ⟨t, ht⟩ := hv.A_fg
  have htA : ∀ g : t, (g : E) ∈ D.A := fun g => ht ▸ Algebra.subset_adjoin g.2
  have hAO : ∀ a ∈ D.A, a ∈ scaledBoundaryNormalization P.chart P.boundaryScale := fun a ha => mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P (mem_chartIntersectBase_of_mem_A P hP ha)
  let cc : Fin ρ × t → E := fun p => ∑ i, Mi p.1 i * θs i p.2
  obtain ⟨s, hs, hs0, hsc⟩ := exists_common_den (scaledBoundaryNormalization P.chart P.boundaryScale) cc fun p =>
    exists_div_scaledBoundaryNormalization_of_mem_K P hP _ (sum_mem fun i _ => mul_mem (hMi _ _) (hK i _ (hv.A_subset_K (htA p.2))))
  let lam : Derivation k E E →ₗ[E] (t → E) :=
    { toFun := fun θ g => s * θ g - ∑ j, θ (f j) * (s * cc (j, g))
      map_add' := fun a b => by
        funext g; simp only [Derivation.add_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r a => by
        funext g
        simp only [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply, mul_sub, Finset.mul_sum,
          mul_assoc]
        ring }
  have hform : ∀ (θ : Derivation k E E) (g : t),
      lam θ g = s * (θ - ∑ i, (∑ j, θ (f j) * Mi j i) • θs i) g := by
    intro θ g
    show s * θ g - ∑ j, θ (f j) * (s * ∑ i, Mi j i * θs i g) = _
    rw [Derivation.sub_apply, derivation_finset_sum_apply, mul_sub]
    congr 1
    simp only [Derivation.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨t, lam, fun θ hθ => ?_, fun θ h0 => ?_, fun θ hθ q => ?_⟩
  · obtain ⟨a, rfl⟩ := hspan θ hθ
    funext g
    have : ∀ i, ∑ j, (∑ l, a l • θs l) (f j) * Mi j i = a i := fun i => by
      rw [← hrec a i]
      exact Finset.sum_congr rfl fun j _ => by rw [derivation_finset_sum_apply]; rfl
    rw [hform]; simp only [this, sub_self]; simp
  · have hz : θ - ∑ i, (∑ j, θ (f j) * Mi j i) • θs i = 0 := by
      refine derivation_eq_zero_of_vanish_on_subalgebra D.K D.A hv.K_eq_fractions _ fun a ha => ?_
      rw [← ht] at ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        have := congrFun h0 ⟨x, hx⟩
        rw [hform] at this
        exact (mul_eq_zero.1 this).resolve_left hs0
      | algebraMap r => exact Derivation.map_algebraMap _ r
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    rw [sub_eq_zero.1 hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hFE i)
  · exact sub_mem (mul_mem hs (hθ.1 _ (hAO _ (htA q))))
      (sum_mem fun j _ => mul_mem (hθ.1 _ (hAO _ (hfA j))) (hsc (j, q)))

variable {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

noncomputable def sharpSliceProjection (hP : P.IsAdmissible n ρ) : scaledBoundaryNormalization P.chart P.boundaryScale →ₐ[k] P.sliceScaledNormalization jH :=
  (jH.comp (Subalgebra.inclusion fun _ hz => scaledBoundaryNormalization_le_R P hP hz)).codRestrict _ fun x =>
    (mem_sliceScaledNormalization_iff P jH).2 ⟨⟨x, scaledBoundaryNormalization_le_R P hP x.2⟩, x.2, rfl⟩

theorem sharpSliceProjection_coe (hP : P.IsAdmissible n ρ) (x : scaledBoundaryNormalization P.chart P.boundaryScale) : ((sharpSliceProjection P jH hP x : P.sliceScaledNormalization jH) : EH) = P.sliceMapExtendByZero jH x :=
  (sliceMapExtendByZero_apply_of_mem_R P jH (scaledBoundaryNormalization_le_R P hP x.2)).symm

theorem sharpSliceProjection_surjective (hP : P.IsAdmissible n ρ) : Function.Surjective (sharpSliceProjection P jH hP) := by
  rintro ⟨w, hw⟩
  obtain ⟨a, ha, rfl⟩ := (mem_sliceScaledNormalization_iff P jH).1 hw
  exact ⟨⟨a, ha⟩, rfl⟩

theorem ut_ne_zero' (hP : P.IsAdmissible n ρ) : P.sliceElement ≠ 0 := fun h => by
  have := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.2.1
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem sharpSliceProjection_eq_zero_iff (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) (x : scaledBoundaryNormalization P.chart P.boundaryScale) :
    sharpSliceProjection P jH hP x = 0 ↔ P.sliceElement⁻¹ * x ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
  have hu := ut_ne_zero' P hP
  rw [← Subtype.coe_inj, sharpSliceProjection_coe, ZeroMemClass.coe_zero, sliceMapExtendByZero_eq_zero_iff_ut_dvd P jH hj (scaledBoundaryNormalization_le_R P hP x.2)]
  constructor
  · rintro ⟨w, hw, he⟩
    have hK := fun z hz => ((hP.2.2.2.1.2.2.2.1 z).2 hz).2
    refine (hP.2.2.2.1.2.2.2.1 _).1 ⟨?_, mul_mem (inv_mem (hK _ (ut_mem_scaledBoundaryNormalization P hP))) (hK _ x.2)⟩
    rw [he, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]; exact hw
  · intro h
    exact ⟨_, scaledBoundaryNormalization_le_R P hP h, by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]⟩

theorem exists_mul_restrict_of_mem_foliationOn (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) (δ : Derivation k (P.sliceScaledNormalization jH) (P.sliceScaledNormalization jH))
    (hδ : δ ∈ foliationOn (P.sliceField jH) (P.sliceFoliation jH) (P.sliceScaledNormalization jH)) :
    ∃ c : scaledBoundaryNormalization P.chart P.boundaryScale, sharpSliceProjection P jH hP c ≠ 0 ∧ ∃ θ ∈ P.sliceTangentDerivations, ∀ x : scaledBoundaryNormalization P.chart P.boundaryScale,
      P.sliceMapExtendByZero jH c * (δ (sharpSliceProjection P jH hP x) : EH) = P.sliceMapExtendByZero jH (θ x) := by
  classical
  haveI := hj.2.2
  obtain ⟨θH, hθH, hres⟩ := hδ
  let T : Set (Derivation k EH EH) := {δ' | ∃ θ ∈ P.sliceTangentDerivations, P.RestrictsToSlice jH θ δ'}
  have hsub : extendedFoliation (P.sliceField jH) (P.sliceFoliation jH) ≤ Submodule.span EH T := by
    refine Submodule.span_le.2 ?_
    rintro η ⟨D', hD', hη⟩
    have key : ∀ D' ∈ P.sliceFoliation jH, ∃ ζ ∈ Submodule.span EH T, ∀ a : P.sliceField jH, ζ (a : EH) = ((D' a : P.sliceField jH) : EH) := by
      intro D' hD'
      induction hD' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨θ, hθ, c, -, δ', hδ', he⟩ := hx
        exact ⟨(laurentMonomial (P.sliceScaledBoundary jH) c)⁻¹ • δ', Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ, hθ, hδ'⟩),
          fun a => (he a).symm⟩
      | zero => exact ⟨0, zero_mem _, fun a => by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, e1⟩ := hx
        obtain ⟨b, hb, e2⟩ := hy
        exact ⟨a + b, add_mem ha hb, fun z => by rw [Derivation.add_apply, e1, e2]; rfl⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, e1⟩ := hx
        exact ⟨(r : EH) • a, Submodule.smul_mem _ _ ha, fun z => by rw [Derivation.smul_apply, e1]; rfl⟩
    obtain ⟨ζ, hζ, e⟩ := key D' hD'
    have : η - ζ = 0 := derivation_eq_zero_of_vanish_on_subalgebra (P.sliceField jH) (P.sliceField jH).toSubalgebra
      (fun x hx => ⟨x, hx, 1, one_mem _, one_ne_zero, by simp⟩) _
      fun a ha => by rw [Derivation.sub_apply, hη ⟨a, ha⟩, e ⟨a, ha⟩, sub_self]
    rw [sub_eq_zero.1 this]; exact hζ
  obtain ⟨m, e, g, hsum⟩ := Submodule.mem_span_set'.1 (hsub hθH)
  choose θ hθ hR using fun i => (g i).2
  let Lf := fractionIntermediateField (P.sliceScaledNormalization jH)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap Lf EH)
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hOL : ∀ w ∈ P.sliceScaledNormalization jH, w ∈ Lf := fun w hw => ⟨w, hw, 1, one_mem _, one_ne_zero, by simp⟩
  have hr1 : ∀ w : Lf, r (w : EH) = w := fun w => LinearMap.congr_fun hr w
  obtain ⟨s, hs, hs0, hse⟩ := exists_common_den (P.sliceScaledNormalization jH) (fun i => ((r (e i) : Lf) : EH)) fun i => (r (e i)).2
  obtain ⟨c, hc⟩ := sharpSliceProjection_surjective P jH hP ⟨s, hs⟩
  choose a ha using fun i => sharpSliceProjection_surjective P jH hP ⟨_, hse i⟩
  have hθO : ∀ i (x : scaledBoundaryNormalization P.chart P.boundaryScale), θ i x ∈ scaledBoundaryNormalization P.chart P.boundaryScale := fun i x => (hθ i).1.2.1 _ x.2
  refine ⟨c, fun h => hs0 (congrArg Subtype.val (hc.symm.trans h)), ∑ i, (a i : E) • θ i, ⟨⟨?_, ?_⟩, ?_⟩, fun x => ?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hθ i).1.1
  · exact (sharpLattice P).sum_mem fun i _ => isLogDerivation_smul (a i).2 (hθ i).1.2
  · rw [derivation_finset_sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [Derivation.smul_apply, (hθ i).2, smul_zero]
  · have hg : ∀ i, (g i : Derivation k EH EH) (sharpSliceProjection P jH hP x : EH) = (sharpSliceProjection P jH hP ⟨_, hθO i x⟩ : EH) := fun i => by
      rw [sharpSliceProjection_coe, sharpSliceProjection_coe]
      exact hR i x x.2 (scaledBoundaryNormalization_le_R P hP x.2) (scaledBoundaryNormalization_le_R P hP (hθO i x))
    have e1 : (δ (sharpSliceProjection P jH hP x) : EH) = ∑ i, (⟨_, hOL _ (sharpSliceProjection P jH hP ⟨_, hθO i x⟩).2⟩ : Lf) • e i := by
      rw [← hres, ← hsum, derivation_finset_sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Derivation.smul_apply, hg, smul_eq_mul, mul_comm]; rfl
    have e2 : (δ (sharpSliceProjection P jH hP x) : EH) = ∑ i, (sharpSliceProjection P jH hP ⟨_, hθO i x⟩ : EH) * (r (e i) : Lf) := by
      have := congrArg (fun z => ((r z : Lf) : EH)) e1
      simp only [map_sum, map_smul, smul_eq_mul] at this
      rw [hr1 ⟨_, hOL _ (δ (sharpSliceProjection P jH hP x)).2⟩] at this
      simpa using this
    have e3 : (∑ i, (a i : E) • θ i) x = ((∑ i, a i * ⟨_, hθO i x⟩ : scaledBoundaryNormalization P.chart P.boundaryScale) : E) := by
      rw [derivation_finset_sum_apply]; push_cast; rfl
    rw [e3, ← sharpSliceProjection_coe P jH hP, ← sharpSliceProjection_coe P jH hP, hc, e2, map_sum, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ha]; push_cast; ring

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in

theorem sliceTangentSaturated {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    SliceLogDerivationsLift k Ω := by
  classical
  intro n ρ E _ _ D P hP _ EH _ _ jH hj zbs hzbs δ hδ
  obtain ⟨hlog, hFE⟩ := Submodule.mem_inf.1 hδ
  haveI := hP.1.satisfiesConditionsWithoutDensity.isAlgebraic
  haveI := scaledBoundaryNormalization_essFiniteType P hP
  obtain ⟨hreg, fb, hfb, e, nl, -, hspan, hdim⟩ := hP.2.2.2.2.2.2.2.2.2.1
  have hu0 := ut_ne_zero' P hP
  have huO := ut_mem_scaledBoundaryNormalization P hP
  have hf0 : (fb none : E) = P.sliceElement := hfb none
  have hf1 : ∀ b, (fb (some b) : E) = scaledBoundary P.chart P.boundaryScale b := fun b => hfb (some b)
  obtain ⟨dd, hdd⟩ := exists_dual_derivations (k := k) (Sum.elim fb nl) (by rw [Set.Sum.elim_range]; exact hspan)
    (by rw [← hdim, Fintype.card_sum, Fintype.card_fin]; rfl)
  have hπz : ∀ b, sharpSliceProjection P jH hP (fb (some b)) = zbs b := fun b => Subtype.ext (by rw [sharpSliceProjection_coe, hf1, hzbs]; rfl)
  obtain ⟨d, hd, hdu, hdz⟩ := lift_logDerivations_of_quotient (sharpSliceProjection P jH hP) (sharpSliceProjection_surjective P jH hP) fb
    (fun x hx => ⟨⟨_, (sharpSliceProjection_eq_zero_iff P jH hP hj x).1 hx⟩, Subtype.ext (by
      push_cast; rw [hf0, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul])⟩)
    ((sharpSliceProjection_eq_zero_iff P jH hP hj _).2 (by rw [hf0, inv_mul_cancel₀ hu0]; exact one_mem _))
    (fun o => dd (.inl o)) (fun i j => by simpa using hdd (.inl i) (.inl j)) δ
    (fun b => by
      rw [hπz]
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hlog b)
      exact ⟨w, by rw [← hw, mul_comm]⟩)
  obtain ⟨dE, hdE⟩ := exists_derivation_extend_of_subalgebra_algebraic (scaledBoundaryNormalization P.chart P.boundaryScale) D.K (exists_div_scaledBoundaryNormalization_of_mem_K P hP) d
  have hdΛ : dE ∈ sharpLattice P := ⟨fun s hs => by rw [hdE ⟨s, hs⟩]; exact SetLike.coe_mem _, fun b => by
    obtain ⟨w, hw⟩ := hdz b
    exact ⟨w, w.2, by rw [← hf1, hdE, hw]; rfl⟩⟩
  have hdEu : dE P.sliceElement = 0 := by rw [← hf0, hdE, hdu]; rfl
  obtain ⟨c, hc0, θ, hθ, hcθ⟩ := exists_mul_restrict_of_mem_foliationOn P jH hP hj δ hFE
  have hdiffΛ : (c : E) • dE - θ ∈ sharpLattice P := (sharpLattice P).sub_mem (isLogDerivation_smul c.2 hdΛ) hθ.1.2
  have hdiff0 : ∀ x : scaledBoundaryNormalization P.chart P.boundaryScale, sharpSliceProjection P jH hP ⟨_, hdiffΛ.1 x x.2⟩ = 0 := by
    intro x
    have e1 : (⟨_, hdiffΛ.1 x x.2⟩ : scaledBoundaryNormalization P.chart P.boundaryScale) = c * d x - ⟨θ x, hθ.1.2.1 _ x.2⟩ :=
      Subtype.ext (by push_cast; rw [Pi.sub_apply, Pi.smul_apply, hdE, smul_eq_mul])
    rw [e1, map_sub, map_mul, hd, sub_eq_zero]
    apply Subtype.ext
    push_cast
    rw [sharpSliceProjection_coe, sharpSliceProjection_coe]; exact hcθ x
  have hη : P.sliceElement⁻¹ • ((c : E) • dE - θ) ∈ sharpLattice P := by
    refine ⟨fun s hs => (sharpSliceProjection_eq_zero_iff P jH hP hj _).1 (hdiff0 ⟨s, hs⟩), fun b => ?_⟩
    obtain ⟨w, hw, he⟩ := hdiffΛ.2 b
    have h1 := hdiff0 (fb (some b))
    have e1 : (⟨_, hdiffΛ.1 _ (fb (some b)).2⟩ : scaledBoundaryNormalization P.chart P.boundaryScale) = fb (some b) * ⟨w, hw⟩ :=
      Subtype.ext (by push_cast; rw [hf1]; exact he)
    rw [e1, map_mul, hπz] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left fun h =>
      zb_ne_zero P jH hP hj b (by rw [← hzbs, h]; rfl)
    exact ⟨_, (sharpSliceProjection_eq_zero_iff P jH hP hj _).1 h2, by rw [Derivation.smul_apply, he, smul_eq_mul]; ring⟩
  obtain ⟨t, lam, hk0, hk1, hlam⟩ := exists_functionals_sharpLattice P hP
  have hV := v_mem_foliationLogDerivations P hP
  have hVu := (v_mem_extendedFoliation_isLogDerivation_apply_ut_eq_one P hP).2.2.1
  have hcop : ∀ (x : E) (a b : ℕ), P.sliceElement ^ a * x ∈ scaledBoundaryNormalization P.chart P.boundaryScale → (c : E) ^ b * x ∈ scaledBoundaryNormalization P.chart P.boundaryScale →
      x ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
    intro x a b
    induction a generalizing x with
    | zero => intro h _; simpa using h
    | succ a ih =>
      intro h1 h2
      have h3 : P.sliceElement * x ∈ scaledBoundaryNormalization P.chart P.boundaryScale := ih _ (by rw [← mul_assoc, ← pow_succ]; exact h1)
        (by rw [mul_left_comm]; exact mul_mem huO h2)
      have h4 : sharpSliceProjection P jH hP (c ^ b * ⟨_, h3⟩) = 0 := (sharpSliceProjection_eq_zero_iff P jH hP hj _).2 (by
        push_cast
        rw [mul_left_comm ((c : E) ^ b), ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]; exact h2)
      rw [map_mul, map_pow] at h4
      have h5 := (sharpSliceProjection_eq_zero_iff P jH hP hj _).1 ((mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ hc0))
      rwa [← mul_assoc, inv_mul_cancel₀ hu0, one_mul] at h5
  have hm := mem_of_ad_descent (scaledBoundaryNormalization P.chart P.boundaryScale) (sharpLattice P) (extendedFoliation D.K D.F) P.normalizedDerivation hV.2.1 huO c.2 hVu
    (fun θ' h => isLogDerivation_lie hV.2 h) (fun θ' h => lie_mem_extendedFoliation hP.1.satisfiesConditionsWithoutDensity.F_lie_closed hV.1 h) lam hk0 hk1 hlam hcop
    (P.sliceElement⁻¹ • dE) (by rw [smul_smul, mul_inv_cancel₀ hu0, one_smul]; exact Submodule.mem_sup_left hdΛ)
    (by
      have : (c : E) • P.sliceElement⁻¹ • dE = P.sliceElement⁻¹ • ((c : E) • dE - θ) + P.sliceElement⁻¹ • θ := by
        rw [← smul_add, sub_add_cancel, smul_comm]
      rw [this]
      exact Submodule.add_mem_sup hη (Submodule.smul_mem (extendedFoliation D.K D.F) _ hθ.1.1))
  obtain ⟨l, hl, φ, hφ, hlφ⟩ := Submodule.mem_sup.1 hm
  have hlu : l P.sliceElement ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hl.1 _ huO
  have hl' : l - l P.sliceElement • P.normalizedDerivation ∈ sharpLattice P := (sharpLattice P).sub_mem hl (isLogDerivation_smul hlu hV.2)
  have hθ0Λ : dE - P.sliceElement • (l - l P.sliceElement • P.normalizedDerivation) ∈ sharpLattice P := (sharpLattice P).sub_mem hdΛ (isLogDerivation_smul huO hl')
  refine ⟨dE - P.sliceElement • (l - l P.sliceElement • P.normalizedDerivation), ⟨⟨?_, hθ0Λ⟩, ?_⟩, fun z hz h => ?_⟩
  · have e1 : dE = P.sliceElement • (l + φ) := by rw [hlφ, smul_smul, mul_inv_cancel₀ hu0, one_smul]
    have e2 : dE - P.sliceElement • (l - l P.sliceElement • P.normalizedDerivation) = P.sliceElement • (φ + l P.sliceElement • P.normalizedDerivation) := by
      rw [e1, ← smul_sub]; congr 1; abel
    rw [e2]
    exact Submodule.smul_mem _ _ (add_mem hφ (Submodule.smul_mem _ _ hV.1))
  · simp [Pi.sub_apply, Pi.smul_apply, hdEu, hVu]
  · have e1 : (⟨_, hθ0Λ.1 z hz⟩ : scaledBoundaryNormalization P.chart P.boundaryScale) = d ⟨z, hz⟩ - ⟨P.sliceElement, huO⟩ * ⟨_, hl'.1 z hz⟩ :=
      Subtype.ext (by push_cast; rw [Pi.sub_apply, Pi.smul_apply, hdE ⟨z, hz⟩, smul_eq_mul])
    have e2 := sharpSliceProjection_coe P jH hP ⟨_, hθ0Λ.1 z hz⟩
    have e3 : sharpSliceProjection P jH hP ⟨P.sliceElement, huO⟩ = 0 :=
      (sharpSliceProjection_eq_zero_iff P jH hP hj _).2 (by rw [inv_mul_cancel₀ hu0]; exact one_mem _)
    rw [← e2, e1, map_sub, map_mul, e3, zero_mul, sub_zero, hd]
    rfl

end Foliation.AllRanks.Local.Slicing
