import Foliation.AllRanks.Local.Slicing.SlicingLemmaAssembly
import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion
import Foliation.AllRanks.Local.Slicing.SliceValuationGroupResidue
import Foliation.AllRanks.Local.Slicing.SliceUnitsAtCentre

universe u

open IsLocalRing Foliation.Curves.Local.Derivations Foliation.Statement.RationalCharts Foliation.AllRanks.Local.Slicing Filter Topology

namespace Foliation.AllRanks.Local.Slicing

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]

theorem exists_eq_div_of_isUnitIn_localizationAt {S : Subalgebra k E} {q : Ideal S} (hq : q.IsPrime) {x : E} (hx : IsUnitIn (localizationAt S q) x) :
    ∃ a b : S, a ∉ q ∧ b ∉ q ∧ x = (a : E) / (b : E) := by
  obtain ⟨hx1, hx0, hx2⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff S q hq _).mp hx1
  obtain ⟨c, d, hd, hcd⟩ := (mem_localizationAt_iff S q hq _).mp hx2
  refine ⟨a, b, ?_, hb, rfl⟩
  intro ha
  have hb0 := coe_ne_zero_of_not_mem_prime S q hq hb
  have hd0 := coe_ne_zero_of_not_mem_prime S q hq hd
  have ha0 : (a : E) ≠ 0 := by
    intro h; apply hx0; rw [h, zero_div]
  have e : a * c = b * d := by
    apply Subtype.ext
    push_cast
    rw [inv_div, eq_div_iff hd0] at hcd
    field_simp at hcd
    linear_combination -hcd
  have : b * d ∈ q := e ▸ q.mul_mem_right c ha
  exact (hq.mem_or_mem this).elim hb hd

theorem div_natCast_mem_rationalSubmodule {Γ : Submodule ℚ ℝ} {x : ℝ} (hx : x ∈ Γ) (N : ℕ) : x / N ∈ Γ := by
  have := Γ.smul_mem ((1 : ℚ) / N) hx
  rw [Rat.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem abs_mem_rationalSubmodule {Γ : Submodule ℚ ℝ} {x : ℝ} (hx : x ∈ Γ) : |x| ∈ Γ := by
  rcases abs_choice x with h | h <;> rw [h]
  · exact hx
  · exact Γ.neg_mem hx

theorem vR_pos {Ω : Type*} [NormedField Ω] {a : Ω} (h0 : a ≠ 0) (h1 : ‖a‖ < 1) : 0 < addValReal a := by
  unfold addValReal
  have := Real.log_neg (norm_pos_iff.mpr h0) h1
  linarith

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

open Slicing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem lowerRankListsExist_of_sliceProperties (h6 : SliceProperties k Ω) : LowerRankListsExist.{u} k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hj cmp hcmp Vh hVh uth huth epsh hepsh qA ρH ups n' hHObj hUn
  classical
  obtain ⟨hqp, hqA, hρH, hn', hups⟩ := hHObj
  have hVal := sliceValuation_of_sliceFlow_of_sliceFoliation (derivationAndFlowOnCompletion_holds k Ω) h6 n ρ E D P EH jH cmp Vh uth epsh qA ρH
    ⟨hP, hGG, hj, hcmp, hVh, huth, hepsh⟩ ⟨hqp, hqA, hρH⟩
  dsimp only at hVal
  obtain ⟨-, hGam, -⟩ := hVal
  obtain ⟨h61, -⟩ := (h6 n ρ E D P hP hGG).2 EH jH hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨M, hMp, hMiff, hOH⟩, -, -⟩ := h61
  obtain ⟨hSH, hP1, hR1, hR1R, hComp, hSl⟩ := hP
  have h5' := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hSH hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSl
  dsimp only at h5'
  obtain ⟨-, -, -, h54⟩ := h5'
  obtain ⟨⟨hadd, hmul, hone, -, -, -, -, -, hker, -⟩, -, hiii, -⟩ := (h54 cmp hcmp).2 Vh hVh uth huth
  have hch : P.chart.IsChart := hSH.isOfRationalType.1
  have hA := hSH.isOfRationalType.2.1
  obtain ⟨-, hHL, hyv, -, -⟩ := hch.isHenselizationAtOrigin
  set Φ := completionFlow Vh uth with hΦ
  let F : P.chart.R → Ω := fun z => epsh (Φ (cmp z))
  have hFmul : ∀ z w, F (z * w) = F z * F w := by
    intro z w; simp only [F, _root_.map_mul, hmul]
  have hFone : F 1 = 1 := by simp only [F, _root_.map_one, hone]
  have hFpow : ∀ z (m : ℕ), F (z ^ m) = F z ^ m := by
    intro z m
    induction m with
    | zero => simp [hFone]
    | succ m ih => rw [pow_succ, hFmul, ih, pow_succ]
  have hFle : ∀ z, ‖F z‖ ≤ 1 := fun z => norm_epsh_le_one P hch cmp hcmp epsh hepsh _
  have hΦsub : ∀ f g, Φ f = Φ (f - g) + Φ g := by
    intro f g; rw [← hadd, sub_add_cancel]
  have hwd : ∀ z w : P.chart.R, jH z = jH w → F z = F w := by
    intro z w h
    have h0 : jH (z - w) = 0 := by rw [_root_.map_sub, h, sub_self]
    have h1 : Φ (cmp (z - w)) = 0 := (hker (z - w)).mpr ((hj.2.1 _).mp h0)
    simp only [F]
    rw [hΦsub (cmp z) (cmp w), ← _root_.map_sub, h1, zero_add]
  have hunit : ∀ z w : P.chart.R, z * w = 1 → F z ≠ 0 := by
    intro z w h h0
    have := hFmul z w
    rw [h, hFone, h0, zero_mul] at this
    exact one_ne_zero this
  have hnotq : ∀ (a : P.sliceAffineRing jH) (z : P.chart.R), jH z = (a : EH) → F z ≠ 0 → a ∉ qA := by
    intro a z hz hF ha
    obtain ⟨z', hz', h0⟩ := (hqA a).mp ha
    exact hF ((hwd z z' (hz.trans hz'.symm)).trans h0)
  have hρF : ∀ (a : P.sliceAffineRing jH) (z : P.chart.R), jH z = (a : EH) → ρH a = F z := by
    intro a z hz
    obtain ⟨z', hz', h'⟩ := hρH a
    rw [← h']
    exact hwd z' z (hz'.trans hz.symm)
  have hρne : ∀ a : P.sliceAffineRing jH, a ∉ qA → ρH a ≠ 0 := by
    intro a ha h0
    apply ha
    rw [hqA]
    obtain ⟨z', hz', h'⟩ := hρH a
    exact ⟨z', hz', h'.trans h0⟩
  have hvalG : ∀ a : P.sliceAffineRing jH, a ∉ qA → addValReal (ρH a) ∈ divisibleValueGroup D.residueField := by
    intro a ha
    rw [← hGam]
    exact Submodule.subset_span ⟨ρH a, ⟨IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩, hρne a ha⟩, rfl⟩

  have hAO : ∀ a : P.sliceAffineRing jH, (a : EH) ∈ P.sliceBaseRing jH := fun a => by rw [hOH]; exact mem_localizationAt_of_mem _ hMp a
  have hOR : ∀ w ∈ P.sliceBaseRing jH, ∃ z : P.chart.R, jH z = w := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := Subalgebra.mem_map.mp hw
    exact ⟨z, rfl⟩
  have hqM : ∀ b : P.sliceAffineRing jH, b ∉ M → b ∉ qA := by
    intro b hb
    have hu : IsUnitIn (P.sliceBaseRing jH) b := by
      by_contra h
      exact hb ((hMiff b).mpr ⟨hAO b, h⟩)
    obtain ⟨-, hb0, hbinv⟩ := hu
    obtain ⟨z, hz⟩ := hOR _ hbinv
    obtain ⟨z0, hz0⟩ := hOR _ (hAO b)
    have h1 : jH (z0 * z) = jH 1 := by rw [_root_.map_mul, hz0, hz, mul_inv_cancel₀ hb0, _root_.map_one]
    have h2 : F z0 * F z = 1 := by rw [← hFmul, hwd _ _ h1, hFone]
    exact hnotq b z0 hz0 (fun h => by rw [h, zero_mul] at h2; exact zero_ne_one h2)
  have hloc : P.sliceBaseRing jH ≤ localizationAt (P.sliceAffineRing jH) qA := by rw [hOH]; exact localizationAt_mono _ hqM

  obtain ⟨hN1, hNM, -, hepU, hKiff, -⟩ := hR1
  have hzR : ∀ b, scaledBoundary P.chart P.boundaryScale b ∈ P.chart.R := fun b => P.chart.R.mul_mem (hR1R.1 b) (P.chart.boundary b).2
  have hzb : ∀ b, P.sliceScaledBoundary jH b = jH ⟨_, hzR b⟩ := by
    intro b; simp only [SliceChoices.sliceScaledBoundary, SliceChoices.sliceMapExtendByZero, dif_pos (hzR b)]
  have hzbO : ∀ b, P.sliceScaledBoundary jH b ^ P.gradingExponent ∈ P.sliceBaseRing jH := by
    intro b
    have hpow : scaledBoundary P.chart P.boundaryScale b ^ P.gradingExponent ∈ chartIntersectBase P.chart := by
      refine ⟨P.chart.R.pow_mem (hzR b) _, ?_⟩
      show scaledBoundary P.chart P.boundaryScale b ^ P.gradingExponent ∈ D.K
      rw [← laurentMonomial_nsmul_single]
      exact (hKiff _).mpr (hNM _)
    rw [hzb, ← map_pow]
    exact Subalgebra.mem_map.mpr ⟨_, hpow, rfl⟩

  choose aU bU haU hbU hU using fun i => exists_eq_div_of_isUnitIn_localizationAt hqp (hups i)
  choose aX bX haX hbX hX using fun i => exists_eq_div_of_isUnitIn_localizationAt hqp (hUn i)
  choose cS dS hdS hS using fun i => (mem_localizationAt_iff (P.sliceAffineRing jH) qA hqp _).mp (hloc (hzbO (.inr i)))

  obtain ⟨-, g1, -, -, hg1P⟩ := hSH.standingConventions
  have hi0 : Nonempty (Fin P.chart.r) := by
    obtain ⟨c, -, hc⟩ := hA.2.2.2.2.2.2.1 _ hg1P
    have hpos := (hSH.satisfiesConditionsWithoutDensity.positiveValues_mem_divisibleValueGroup _ hg1P).2
    by_contra h
    rw [not_nonempty_iff] at h
    rw [hc, Finset.univ_eq_empty, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨i0⟩ := hi0

  have hxlt : ∀ i, ‖P.chart.toAmbient (P.chart.monomialParam i)‖ < 1 := fun i => (hch.not_isUnit_iff_norm_toAmbient_lt_one _).mp (hyv (.inl i))
  have hgn : ‖ρH (aX i0)‖ < 1 := by
    obtain ⟨za, hza⟩ := hOR _ (hAO (aX i0))
    obtain ⟨zb', hzb'⟩ := hOR _ (hAO (bX i0))
    have hb0 := coe_ne_zero_of_not_mem_prime _ qA hqp (hbX i0)
    have e1 : jH za = jH (⟨_, hzR (.inl i0)⟩ ^ P.gradingExponent * zb') := by
      rw [hza, _root_.map_mul, map_pow, ← hzb, hzb', hX i0, div_mul_cancel₀ _ hb0]
    rw [hρF _ za hza, hwd _ _ e1, hFmul, hFpow, norm_mul, norm_pow]
    have hzs : (⟨_, hzR (.inl i0)⟩ : P.chart.R) = ⟨_, hR1R.1 (.inl i0)⟩ * P.chart.monomialParam i0 := Subtype.ext rfl
    have hFz : ‖F ⟨_, hzR (.inl i0)⟩‖ < 1 := by
      rw [hzs, hFmul, norm_mul]
      obtain ⟨w, hw, -, hΦx⟩ := hiii (.inl i0) (Or.inl rfl)
      have hc : cmp (P.chart.monomialParam i0) = MvPowerSeries.X (.inl i0) := hcmp.2 (.inl i0)
      have hFx : F (P.chart.monomialParam i0) = epsh w * P.chart.toAmbient (P.chart.monomialParam i0) := by
        simp only [F]
        rw [hc, hΦx, _root_.map_mul, ← hc, hepsh.1]
      rw [hFx, norm_mul]
      have h1 := hFle ⟨_, hR1R.1 (.inl i0)⟩
      have h2 : ‖epsh w‖ ≤ 1 := norm_epsh_le_one P hch cmp hcmp epsh hepsh w
      calc ‖F ⟨_, hR1R.1 (.inl i0)⟩‖ * (‖epsh w‖ * ‖P.chart.toAmbient (P.chart.monomialParam i0)‖)
          ≤ 1 * (1 * ‖P.chart.toAmbient (P.chart.monomialParam i0)‖) := by gcongr
        _ < 1 := by rw [one_mul, one_mul]; exact hxlt i0
    calc ‖F ⟨_, hzR (.inl i0)⟩‖ ^ P.gradingExponent * ‖F zb'‖ ≤ ‖F ⟨_, hzR (.inl i0)⟩‖ ^ P.gradingExponent * 1 := by
          gcongr; exact hFle _
      _ < 1 := by
          rw [mul_one]
          exact pow_lt_one₀ (norm_nonneg _) hFz hN1.ne'

  have hut : P.sliceElement ∈ P.chart.R := by
    obtain ⟨w, hw, he⟩ := hSl.2.2.1
    rw [show P.sliceElement = P.sliceCoefficient * laurentMonomial (scaledBoundary P.chart P.boundaryScale) P.sliceExponent from rfl, he]
    exact P.chart.R.mul_mem hw.1 (P.chart.u P.sliceCoordinate).2
  have hutn : ‖epsh uth‖ < 1 := by
    obtain ⟨h, hh⟩ := huth
    rw [← hh, hepsh.1]
    refine (hch.not_isUnit_iff_norm_toAmbient_lt_one _).mp ?_
    intro hU
    obtain ⟨w, hw, he⟩ := hSl.2.2.1
    obtain ⟨hw1, hw0, hwinv⟩ := hw
    have e : (P.chart.u P.sliceCoordinate) = ⟨w⁻¹, hwinv⟩ * ⟨P.sliceElement, h⟩ := Subtype.ext (by
      push_cast
      rw [show P.sliceElement = P.sliceCoefficient * laurentMonomial (scaledBoundary P.chart P.boundaryScale) P.sliceExponent from rfl, he, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul])
    have hmax : ¬ IsUnit (P.chart.u P.sliceCoordinate) := hyv (.inr (.inr P.sliceCoordinate))
    exact hmax (by
      show IsUnit (P.chart.u P.sliceCoordinate)
      rw [e]
      refine IsUnit.mul ?_ hU
      exact ⟨⟨⟨w⁻¹, hwinv⟩, ⟨w, hw1⟩, Subtype.ext (by push_cast; exact inv_mul_cancel₀ hw0),
        Subtype.ext (by push_cast; exact mul_inv_cancel₀ hw0)⟩, rfl⟩)
  set L := P.chart.valuationXPrime i0 with hL
  have hLpos : 0 < L := vR_pos (hA.2.2.2.1 i0) (hxlt i0)
  have hLG : L ∈ divisibleValueGroup D.residueField := hA.2.2.2.2.1 i0
  have hT : Tendsto (fun m : ℕ => Real.exp (-(L / m))) atTop (𝓝 1) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat L).neg)
    rw [neg_zero] at h
    have := (Real.continuous_exp.tendsto 0).comp h
    rwa [Real.exp_zero] at this
  obtain ⟨m, hm1, hm⟩ := ((eventually_ge_atTop 1).and ((tendsto_order.1 hT).1 _ hutn)).exists
  set e := L / m with he
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hepos : 0 < e := div_pos hLpos hm0
  have heG : e ∈ divisibleValueGroup D.residueField := div_natCast_mem_rationalSubmodule hLG m

  let MonH : Finset (P.sliceAffineRing jH) := Finset.univ.image aU ∪ Finset.univ.image bU ∪ Finset.univ.image aX ∪
    Finset.univ.image bX ∪ Finset.univ.image (fun i => bU i * dS i)
  have hMonq : ∀ a ∈ MonH, a ∉ qA := by
    intro a ha
    simp only [MonH, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact haU i
    · exact hbU i
    · exact haX i
    · exact hbX i
    · intro h
      exact (hqp.mem_or_mem h).elim (hbU i) (hdS i)
  let pv : P.sliceAffineRing jH × P.sliceAffineRing jH → ℝ := fun p => |addValReal (ρH p.1) - addValReal (ρH p.2)| / P.gradingExponent
  let PosH : Finset ℝ := D.positiveValues ∪ Finset.univ.image P.chart.valuationXPrime ∪ {e} ∪ {addValReal (ρH (aX i0))} ∪
    ((MonH ×ˢ MonH).image pv).filter (· ≠ 0)
  have hgM : aX i0 ∈ MonH :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hMonG : ∀ a ∈ MonH, addValReal (ρH a) ∈ divisibleValueGroup D.residueField := fun a ha => hvalG a (hMonq a ha)
  have hPos : ∀ γ ∈ PosH, γ ∈ divisibleValueGroup D.residueField ∧ 0 < γ := by
    intro γ hγ
    simp only [PosH, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_product] at hγ
    rcases hγ with (((hγ | ⟨j, rfl⟩) | rfl) | rfl) | ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hne⟩
    · exact hSH.satisfiesConditionsWithoutDensity.positiveValues_mem_divisibleValueGroup γ hγ
    · exact ⟨hA.2.2.2.2.1 j, vR_pos (hA.2.2.2.1 j) (hxlt j)⟩
    · exact ⟨heG, hepos⟩
    · exact ⟨hMonG _ hgM, vR_pos (hρne _ (hMonq _ hgM)) hgn⟩
    · refine ⟨div_natCast_mem_rationalSubmodule (abs_mem_rationalSubmodule (Submodule.sub_mem _ (hMonG a ha) (hMonG b hb))) _, ?_⟩
      exact lt_of_le_of_ne (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (Ne.symm hne)
  refine ⟨MonH, PosH, e, ⟨hMonq, ?_, ?_, ?_, ?_, ?_, ?_, heG, hepos, ?_, hPos⟩, ?_, ?_⟩
  · intro i
    exact ⟨aU i, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), bU i, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))), coe_ne_zero_of_not_mem_prime _ qA hqp (hbU i), hU i⟩
  · intro i
    exact ⟨aX i, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))), bX i, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))), coe_ne_zero_of_not_mem_prime _ qA hqp (hbX i), hX i⟩
  · intro γ hγ
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hγ)))
  · intro j
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  · intro i a ha b hb _ _ hne
    have hne' : |addValReal (ρH a) - addValReal (ρH b)| / P.gradingExponent ≠ 0 :=
      div_ne_zero (abs_ne_zero.mpr hne) (by exact_mod_cast hN1.ne')
    simp only [PosH, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
    exact Or.inr ⟨⟨(a, b), ⟨ha, hb⟩, rfl⟩, hne'⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  · calc ‖epsh uth‖ < Real.exp (-(L / m)) := hm
      _ = Real.exp (-e) := by rw [he]
  ·
    intro i
    refine ⟨bU i * dS i, ?_, ?_⟩
    · show bU i * dS i ∈ MonH
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    show IsIntegral (P.sliceAffineRing jH) (((bU i * dS i : P.sliceAffineRing jH) : EH) * n' i)
    obtain ⟨N, hN⟩ : ∃ N, P.gradingExponent = N + 1 := ⟨P.gradingExponent - 1, by omega⟩
    have hb0 := coe_ne_zero_of_not_mem_prime _ qA hqp (hbU i)
    have hd0 := coe_ne_zero_of_not_mem_prime _ qA hqp (hdS i)
    have key : (((bU i * dS i : P.sliceAffineRing jH) : EH) * n' i) ^ P.gradingExponent =
        ((bU i ^ N * aU i * dS i ^ N * cS i : P.sliceAffineRing jH) : EH) := by
      rw [hn' i, mul_pow, mul_pow, hU i, hS i]
      push_cast
      rw [hN]
      field_simp
      ring
    refine IsIntegral.of_pow hN1 ?_
    rw [key]
    exact (isIntegral_algebraMap : IsIntegral (P.sliceAffineRing jH) (algebraMap (P.sliceAffineRing jH) EH (bU i ^ N * aU i * dS i ^ N * cS i)))
  ·
    refine ⟨aX i0, hgM, hgn, ?_⟩
    show addValReal (ρH (aX i0)) ∈ PosH
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))

end Foliation.AllRanks.Local.Slicing
