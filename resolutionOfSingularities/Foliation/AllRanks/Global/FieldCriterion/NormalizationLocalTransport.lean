import Foliation.AllRanks.Global.FieldCriterion.IntegralityDenominators
import Foliation.AllRanks.Global.FieldCriterion.ClosedPointBelowBlowup
import Foliation.AllRanks.Global.Stages.EtaleChartPrimesLieOver

noncomputable section

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Stages Classical

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Aux

variable (K : IntermediateField k E)

theorem mem_integralClosureIn_iff (R : Subalgebra k K) (L : IntermediateField k E) (x : E) :
    x ∈ integralClosureIn K R L ↔ IsIntegral (Statement.mapToExtension K R) x ∧ x ∈ L := by
  unfold integralClosureIn
  simp only [Algebra.mem_inf, Subalgebra.mem_restrictScalars, mem_integralClosure_iff,
    IntermediateField.mem_toSubalgebra]

theorem autImage_symm_autImage (σ : E ≃ₐ[K] E) (O : Subalgebra k E) : autImage K σ.symm (autImage K σ O) = O := by
  ext x
  rw [mem_autImage_iff_symm_mem, mem_autImage_iff_symm_mem, AlgEquiv.symm_symm, σ.symm_apply_apply]

theorem dominates_toE_autImage (σ : E ≃ₐ[K] E) (R : Subalgebra k K) {O : Subalgebra k E}
    (h : Dominates O (Statement.mapToExtension K R)) : Dominates (autImage K σ O) (Statement.mapToExtension K R) := by
  apply dominates_toE_of_autImage K σ.symm R
  rw [autImage_symm_autImage]; exact h

theorem isUnitIn_toE_of_isUnitIn {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn (Statement.mapToExtension K R) (x : E) :=
  ⟨⟨x, h.1, rfl⟩, (map_ne_zero K.val).2 h.2.1, ⟨x⁻¹, h.2.2, map_inv₀ K.val x⟩⟩

theorem isUnitIn_pow_of_isUnitIn {R : Subalgebra k E} {a : E} (h : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero => exact ⟨by simpa using R.one_mem, by simp, by simpa using R.one_mem⟩
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul_of_isUnitIn_of_isUnitIn ih h

end Aux

variable (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)

def NormalizationLocalAlongEtale : Prop :=
  ∀ (R : Subalgebra k K) (A B : Subalgebra k E) (P : Ideal A) (Q : Ideal B), P.IsPrime → Q.IsPrime →
    IsNormalDomE B → A ≤ B → idealSet Q ∩ (A : Set E) = idealSet P → IsEtaleOverAt A B (idealSet Q) →
    Dominates (locE A P) (Statement.mapToExtension K R) →
    (∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (A : Set E))), M.IsMaximal ∧
      locE A P = locE (integralClosureIn K R (IntermediateField.adjoin k (A : Set E))) M) →
    ∃ M : Ideal (integralClosureIn K R (IntermediateField.adjoin k (B : Set E))), M.IsMaximal ∧
      locE B Q = locE (integralClosureIn K R (IntermediateField.adjoin k (B : Set E))) M

theorem exists_etale_normalizationLocal_of_fg_isEtaleOverAt [Desingularization.PerfectBaseField k] (hZE : NormalizationLocalAlongEtale K) {Y : Model k K} (hYv : IsNormalVariety Y) {y' : Subalgebra k K}
    (hy' : y' ∈ Y) {C' : Subalgebra k E} (hC'fg : C'.FG) {P' : Ideal C'} (hP'p : P'.IsPrime)
    (hloC' : Dominates (locE C' P') (Statement.mapToExtension K y'))
    {M' : Ideal (integralClosureIn K y' (IntermediateField.adjoin k (C' : Set E)))} (hM' : M'.IsMaximal)
    (hO'D : locE C' P' = locE (integralClosureIn K y' (IntermediateField.adjoin k (C' : Set E))) M')
    {B'' : Subalgebra k E} {Q'' : Ideal B''} (hσC : C' ≤ B'') (hB''n : IsNormalDomE B'') (hQ'' : Q''.IsPrime)
    (hmemP' : ∀ b : C', b ∈ P' ↔ (b : E) ∈ idealSet Q'') (hEt : IsEtaleOverAt C' B'' (idealSet Q'')) :
  ∃ (B₁ : Subalgebra k E) (Q₁ : Ideal B₁), B'' ≤ B₁ ∧ IsNormalDomE B₁ ∧ Q₁.IsPrime ∧
    idealSet Q₁ ∩ (B'' : Set E) = idealSet Q'' ∧ IsEtaleOverAt B'' B₁ (idealSet Q₁) ∧
    (∃ M : Ideal (integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))), M.IsMaximal ∧
      locE B₁ Q₁ = locE (integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))) M) ∧
    ∃ (A₀ : Subalgebra k K) (C₀ : Subalgebra k E), IsAffineChart A₀ ∧ spec A₀ ⊆ Y ∧ y' ∈ spec A₀ ∧
      Statement.mapToExtension K A₀ ≤ C₀ ∧ (∀ c ∈ C₀, IsIntegral (Statement.mapToExtension K A₀) c) ∧ C₀ ≤ B₁ ∧ IsEtaleOverAt C₀ B₁ (idealSet Q₁) ∧
      InvariantIdeals.fractionFieldIn C₀ ≤ InvariantIdeals.fractionFieldIn C' := by
  have hzA := hZE
  have hloC0 := hloC'
  obtain ⟨O', hO'⟩ : ∃ O' : Subalgebra k E, locE C' P' = O' := ⟨_, rfl⟩

  rw [hO'] at hloC'
  have hTO' : Statement.mapToExtension K y' ≤ O' := hloC'.1
  have hQQ : ∀ b : C', b ∉ P' → (⟨b, hσC b.2⟩ : B'') ∉ Q'' := by
    intro b hb hbQ
    exact hb ((hmemP' b).2 ⟨_, hbQ, rfl⟩)
  have hO'O'' : O' ≤ locE B'' Q'' := hO' ▸ locE_mono_of_prime_trace hσC hQQ
  have hunitQ : ∀ x ∈ B'', IsUnitIn O' x → x ∉ idealSet Q'' := by
    intro x _ hU hxQ
    obtain ⟨q, hq, rfl⟩ := hxQ
    have := isUnitIn_of_le_subalgebra' hO'O'' hU
    exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hQ'' q).1 this hq
  have hC'O' : ∀ x ∈ C', x ∈ O' := fun x hx => hO' ▸ Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitParts.le_localization C' P' hx
  have hO'C : ∀ x ∈ O', ∃ c ∈ C', ∃ t ∈ C', IsUnitIn O' t ∧ x = c / t := by
    intro x hx
    rw [← hO'] at hx ⊢
    obtain ⟨c, t, ht, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hP'p).1 hx
    exact ⟨c, c.2, t, t.2, (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hP'p t).2 ht, rfl⟩
  have hO'L : ∀ x ∈ O', x ∈ IntermediateField.adjoin k (C' : Set E) := by
    intro x hx
    obtain ⟨c, hc, t, ht, -, rfl⟩ := hO'C x hx
    exact div_mem (IntermediateField.subset_adjoin k _ hc) (IntermediateField.subset_adjoin k _ ht)
  have hD'O' : ∀ d ∈ integralClosureIn K y' (IntermediateField.adjoin k (C' : Set E)), d ∈ O' := by
    intro d hd
    rw [← hO', hO'D]; exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitParts.le_localization _ M' hd
  have hO'frac : ∀ x ∈ O', ∃ d ∈ integralClosureIn K y' (IntermediateField.adjoin k (C' : Set E)), ∃ e ∈ integralClosureIn K y' (IntermediateField.adjoin k (C' : Set E)), IsUnitIn O' e ∧ x = d / e := by
    intro x hx
    rw [← hO', hO'D] at hx
    obtain ⟨d, e, he, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hM'.isPrime).1 hx
    refine ⟨d, d.2, e, e.2, ?_, rfl⟩
    rw [← hO', hO'D]; exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hM'.isPrime e).2 he

  obtain ⟨A₀, hA₀, hy'A₀, hA₀Y⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).pt hYv hy'
  obtain ⟨p, hp, hy'eq⟩ := id hy'A₀
  have hRT : (Statement.mapToExtension K A₀) ≤ (Statement.mapToExtension K y') := Subalgebra.map_mono (fun x hx => by rw [hy'eq]; exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitParts.le_localization A₀ p hx)

  let UA : Set E := {a | a ∈ (Statement.mapToExtension K A₀) ∧ IsUnitIn (Statement.mapToExtension K y') a}
  have hUAR : UA ⊆ (Statement.mapToExtension K A₀) := fun a ha => ha.1
  have hUA1 : (1 : E) ∈ UA := ⟨(Statement.mapToExtension K A₀).one_mem, (Statement.mapToExtension K y').one_mem, one_ne_zero, by simpa using (Statement.mapToExtension K y').one_mem⟩
  have hUAm : ∀ a ∈ UA, ∀ b ∈ UA, a * b ∈ UA := fun a ha b hb => ⟨(Statement.mapToExtension K A₀).mul_mem ha.1 hb.1, isUnitIn_mul_of_isUnitIn_of_isUnitIn ha.2 hb.2⟩
  have hden : ∀ c ∈ Statement.mapToExtension K y', ∃ a ∈ UA, a * c ∈ (Statement.mapToExtension K A₀) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hy'eq] at hz
    obtain ⟨α, β, hβ, rfl⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hp).1 hz
    have hβ0 : (β : K) ≠ 0 := Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.coe_ne_zero_of_not_mem hβ
    refine ⟨K.val β, ⟨⟨β, β.2, rfl⟩, ?_⟩, ⟨α, α.2, ?_⟩⟩
    · have hU := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp β).2 hβ
      rw [← hy'eq] at hU
      exact isUnitIn_toE_of_isUnitIn K hU
    · show K.val α = K.val β * K.val ((α : K) / β)
      rw [← map_mul, mul_div_cancel₀ _ hβ0]

  obtain ⟨s', hs'⟩ := hC'fg
  have hRO' : ∀ a ∈ (Statement.mapToExtension K A₀), a ∈ O' := fun a ha => hTO' (hRT ha)
  have hgen : ∀ x ∈ s', ∃ n₁ n₂ : E, IsIntegral (Statement.mapToExtension K A₀) n₁ ∧ IsIntegral (Statement.mapToExtension K A₀) n₂ ∧ n₁ ∈ IntermediateField.adjoin k (C' : Set E) ∧ n₂ ∈ IntermediateField.adjoin k (C' : Set E) ∧ IsUnitIn O' n₂ ∧
      x = n₁ / n₂ := by
    intro x hx
    have hxC : x ∈ C' := by rw [← hs']; exact Algebra.subset_adjoin hx
    obtain ⟨d, hd, e, he, heU, rfl⟩ := hO'frac x (hC'O' x hxC)
    obtain ⟨hdi, hdL⟩ := (mem_integralClosureIn_iff K y' (IntermediateField.adjoin k (C' : Set E)) d).1 hd
    obtain ⟨hei, heL⟩ := (mem_integralClosureIn_iff K y' (IntermediateField.adjoin k (C' : Set E)) e).1 he
    obtain ⟨a₁, ha₁, hi₁⟩ := exists_mul_isIntegral_of_denominators hRT UA hUAR hUA1 hUAm hden hdi
    obtain ⟨a₂, ha₂, hi₂⟩ := exists_mul_isIntegral_of_denominators hRT UA hUAR hUA1 hUAm hden hei
    have ia₁ : IsIntegral (Statement.mapToExtension K A₀) a₁ := isIntegral_algebraMap (R := (Statement.mapToExtension K A₀)) (A := E) (x := ⟨a₁, ha₁.1⟩)
    have ia₂ : IsIntegral (Statement.mapToExtension K A₀) a₂ := isIntegral_algebraMap (R := (Statement.mapToExtension K A₀)) (A := E) (x := ⟨a₂, ha₂.1⟩)
    have hU₁ : IsUnitIn O' a₁ := isUnitIn_of_le_subalgebra' hTO' ha₁.2
    have hU₂ : IsUnitIn O' a₂ := isUnitIn_of_le_subalgebra' hTO' ha₂.2
    have ha0 : a₁ * a₂ ≠ 0 := (isUnitIn_mul_of_isUnitIn_of_isUnitIn hU₁ hU₂).2.1
    have haL : a₁ * a₂ ∈ IntermediateField.adjoin k (C' : Set E) := mul_mem (hO'L _ (hRO' _ ha₁.1)) (hO'L _ (hRO' _ ha₂.1))
    refine ⟨a₁ * a₂ * d, a₁ * a₂ * e, ?_, ?_, mul_mem haL hdL, mul_mem haL heL, isUnitIn_mul_of_isUnitIn_of_isUnitIn (isUnitIn_mul_of_isUnitIn_of_isUnitIn hU₁ hU₂) heU, ?_⟩
    · rw [show a₁ * a₂ * d = a₂ * (a₁ * d) by ring]; exact ia₂.mul hi₁
    · rw [show a₁ * a₂ * e = a₁ * (a₂ * e) by ring]; exact ia₁.mul hi₂
    · rw [mul_div_mul_left _ _ ha0]
  choose! f₁ f₂ hf using hgen
  let S₁ : Finset E := s'.image f₁ ∪ s'.image f₂
  have hS₁ : ∀ z ∈ S₁, IsIntegral (Statement.mapToExtension K A₀) z ∧ z ∈ IntermediateField.adjoin k (C' : Set E) := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      exact ⟨(hf x hx).1, (hf x hx).2.2.1⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      exact ⟨(hf x hx).2.1, (hf x hx).2.2.2.1⟩

  let A' : Subalgebra k E := (Statement.mapToExtension K A₀) ⊔ Algebra.adjoin k (S₁ : Set E)
  have hA'fg : A'.FG := Subalgebra.FG.sup (hA₀.1.map K.val) (Subalgebra.fg_adjoin_finset S₁)
  have hRA' : (Statement.mapToExtension K A₀) ≤ A' := le_sup_left
  have hS₁A' : ∀ z ∈ S₁, z ∈ A' := fun z hz => (le_sup_right : Algebra.adjoin k (S₁ : Set E) ≤ A')
    (Algebra.subset_adjoin hz)
  have hA'int : ∀ a ∈ A', IsIntegral (Statement.mapToExtension K A₀) a := by
    have hle : A' ≤ (integralClosure (Statement.mapToExtension K A₀) E).restrictScalars k := by
      refine sup_le (fun x hx => ?_) (Algebra.adjoin_le (fun z hz => ?_))
      · exact isIntegral_algebraMap (R := (Statement.mapToExtension K A₀)) (A := E) (x := ⟨x, hx⟩)
      · exact (hS₁ z hz).1
    intro a ha; exact hle ha
  have hA'L : A' ≤ (IntermediateField.adjoin k (C' : Set E)).toSubalgebra := by
    refine sup_le (fun x hx => hO'L x (hRO' x hx)) (Algebra.adjoin_le (fun z hz => (hS₁ z hz).2))
  let C₀ : Subalgebra k E := normE A'
  have hC₀fg : C₀.FG := normE_fg A' hA'fg
  have hA'C₀ : A' ≤ C₀ := self_le_normE A'
  have hC₀int : ∀ c ∈ C₀, IsIntegral (Statement.mapToExtension K A₀) c := fun c hc =>
    isIntegral_trans_of_le_subalgebra hRA' hA'int ((mem_normE_iff A' c).1 hc).1
  have hC₀L : ∀ c ∈ C₀, c ∈ IntermediateField.adjoin k (C' : Set E) := by
    intro c hc
    have h2 := ((mem_normE_iff A' c).1 hc).2
    have hle : IntermediateField.adjoin k (A' : Set E) ≤ IntermediateField.adjoin k (C' : Set E) := IntermediateField.adjoin_le_iff.2 (fun x hx => hA'L hx)
    exact hle h2
  have hC₀O' : ∀ c ∈ C₀, c ∈ O' := fun c hc =>
    hD'O' c ((mem_integralClosureIn_iff K y' (IntermediateField.adjoin k (C' : Set E)) c).2 ⟨isIntegral_of_le_subalgebra hRT (hC₀int c hc), hC₀L c hc⟩)

  let U' : Set E := {x | x ∈ C' ∧ IsUnitIn O' x}
  obtain ⟨s₀, hs₀⟩ := hC₀fg
  obtain ⟨t, ⟨htC', htU⟩, hts⟩ := exists_mem_awayE_of_finset_fractions (A := C') U' (fun x hx => hx.1) ⟨C'.one_mem, O'.one_mem, one_ne_zero,
      by simpa using O'.one_mem⟩ (fun a ha b hb => ⟨C'.mul_mem ha.1 hb.1, isUnitIn_mul_of_isUnitIn_of_isUnitIn ha.2 hb.2⟩)
      (fun h => h.2.2.1 rfl) s₀ (fun z hz => by
        have hzC₀ : z ∈ C₀ := by rw [← hs₀]; exact Algebra.subset_adjoin hz
        obtain ⟨c, hc, t, ht, htU, e⟩ := hO'C z (hC₀O' z hzC₀)
        exact ⟨c, hc, t, ⟨ht, htU⟩, e⟩)
  have hC₀t : C₀ ≤ awayE C' t := by rw [← hs₀]; exact Algebra.adjoin_le (fun z hz => hts z hz)

  let U₀ : Set E := {x | x ∈ C₀ ∧ IsUnitIn O' x}
  obtain ⟨u, ⟨huC₀, huU⟩, hus⟩ := exists_mem_awayE_of_finset_fractions (A := C₀) U₀ (fun x hx => hx.1) ⟨C₀.one_mem, O'.one_mem, one_ne_zero,
      by simpa using O'.one_mem⟩ (fun a ha b hb => ⟨C₀.mul_mem ha.1 hb.1, isUnitIn_mul_of_isUnitIn_of_isUnitIn ha.2 hb.2⟩)
      (fun h => h.2.2.1 rfl) s' (fun x hx => by
        refine ⟨f₁ x, hA'C₀ (hS₁A' _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ hx))), f₂ x,
          ⟨hA'C₀ (hS₁A' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ hx))), (hf x hx).2.2.2.2.1⟩,
          (hf x hx).2.2.2.2.2⟩)
  have hC'u : C' ≤ awayE C₀ u := by rw [← hs']; exact Algebra.adjoin_le (fun x hx => hus x hx)
  have ht0 : t ≠ 0 := htU.2.1
  have hu0 : u ≠ 0 := huU.2.1
  obtain ⟨v, hvC₀, c, hcC', n, m, hucn, -, hv0, hc0, hswap⟩ := awayE_mul_eq_of_mutual_awayE htC' huC₀ ht0 hu0 hC₀t hC'u

  have hcU : IsUnitIn O' c := by
    have : c = u * t ^ n := by rw [hucn]; field_simp
    rw [this]; exact isUnitIn_mul_of_isUnitIn_of_isUnitIn huU (isUnitIn_pow_of_isUnitIn htU n)
  have hgC' : t * c ∈ C' := C'.mul_mem htC' hcC'
  have hg0 : t * c ≠ 0 := mul_ne_zero ht0 hc0
  have hgU : IsUnitIn O' (t * c) := isUnitIn_mul_of_isUnitIn_of_isUnitIn htU hcU
  have hgB'' : t * c ∈ B'' := hσC hgC'
  have hgQ : t * c ∉ idealSet Q'' := hunitQ _ hgB'' hgU

  have hB''B₁ : B'' ≤ awayE B'' (t * c) := subalgebra_le_awayE B'' _
  have hB₁n : IsNormalDomE (awayE B'' (t * c)) := CoarseIdeal.isNormalDomE_awayE hB''n hgB'' hg0
  have hgO'' : (t * c)⁻¹ ∈ locE B'' Q'' :=
    ((Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hQ'' ⟨t * c, hgB''⟩).2 (fun h => hgQ ⟨_, h, rfl⟩)).2.2
  have hB₁O'' : awayE B'' (t * c) ≤ locE B'' Q'' :=
    CoarseIdeal.awayE_le (fun x hx => Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitParts.le_localization B'' Q'' hx) hgO''
  haveI : IsLocalRing (locE B'' Q'') := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hQ'')
  let Q₁ : Ideal (awayE B'' (t * c)) :=
    (IsLocalRing.maximalIdeal (locE B'' Q'')).comap (Subalgebra.inclusion hB₁O'')
  have hQ₁ : Q₁.IsPrime := Ideal.IsPrime.comap _
  have hmemQ₁ : ∀ b : awayE B'' (t * c), b ∈ Q₁ ↔ ¬ IsUnitIn (locE B'' Q'') (b : E) := by
    intro b
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).isU_iff,
      Subalgebra.coe_inclusion]
  have htr₁ : idealSet Q₁ ∩ (B'' : Set E) = idealSet Q'' := by
    ext x
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hxB⟩
      refine ⟨⟨b, hxB⟩, ?_, rfl⟩
      by_contra hq
      exact (hmemQ₁ b).1 hb ((Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hQ'' ⟨b, hxB⟩).2 hq)
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨⟨q, hB''B₁ q.2⟩, (hmemQ₁ _).2 (fun hU => (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hQ'' q).1 hU hq), rfl⟩, q.2⟩
  have hnotQ₁ : ∀ x ∈ B'', x ∉ idealSet Q'' → x ∉ idealSet Q₁ := by
    intro x hx hxQ h
    apply hxQ
    rw [← htr₁]; exact ⟨h, hx⟩
  have hEt₁ : IsEtaleOverAt B'' (awayE B'' (t * c)) (idealSet Q₁) := by
    refine ⟨hB''B₁, 1, (awayE B'' (t * c)).one_mem, ?_, ?_⟩
    · rintro ⟨b, hb, hb1⟩
      have : b = 1 := Subtype.ext hb1
      rw [this] at hb
      exact hQ₁.ne_top ((Ideal.eq_top_iff_one _).2 hb)
    · exact CoarseIdeal.isEtaleOver_trans (isEtaleOver_awayE B'' _ hgB'' hg0)
        (isEtaleOver_awayE _ 1 (awayE B'' (t * c)).one_mem one_ne_zero)
  have htrC' : idealSet Q₁ ∩ (C' : Set E) = idealSet P' := by
    ext x
    constructor
    · rintro ⟨hxQ, hxC⟩
      have hxQ'' : x ∈ idealSet Q'' := by rw [← htr₁]; exact ⟨hxQ, hσC hxC⟩
      exact ⟨⟨x, hxC⟩, (hmemP' ⟨x, hxC⟩).2 hxQ'', rfl⟩
    · rintro ⟨b, hb, rfl⟩
      have hbQ := (hmemP' b).1 hb
      have h2 : (b : E) ∈ idealSet Q₁ ∩ (B'' : Set E) := by rw [htr₁]; exact hbQ
      exact ⟨h2.1, b.2⟩
  obtain ⟨-, g₁, hg₁B, hg₁Q, hEtg₁⟩ := hEt
  have hcomm : awayE (awayE B'' (t * c)) g₁ = awayE (awayE B'' g₁) (t * c) := CoarseIdeal.awayE_comm B'' _ _
  have hEtC'B₁ : IsEtaleOverAt C' (awayE B'' (t * c)) (idealSet Q₁) := by
    refine ⟨hσC.trans hB''B₁, g₁, hB''B₁ hg₁B, hnotQ₁ g₁ hg₁B hg₁Q, ?_⟩
    rw [hcomm]
    exact CoarseIdeal.isEtaleOver_trans hEtg₁
      (isEtaleOver_awayE _ _ (subalgebra_le_awayE B'' g₁ hgB'') hg0)
  have hzB₁ := hzA y' C' (awayE B'' (t * c)) P' Q₁ hP'p hQ₁ hB₁n (hσC.trans hB''B₁) htrC' hEtC'B₁ hloC0
    ⟨M', hM', hO' ▸ hO'D⟩

  have htinv : t⁻¹ ∈ awayE B'' (t * c) := by
    have : t⁻¹ = c * (t * c)⁻¹ := by field_simp
    rw [this]; exact mul_mem (hB''B₁ (hσC hcC')) (inv_mem_awayE_self B'' _)
  have hC₀B₁ : C₀ ≤ awayE B'' (t * c) := hC₀t.trans (CoarseIdeal.awayE_le (hσC.trans hB''B₁) htinv)
  have hEtC₀ : IsEtaleOverAt C₀ (awayE B'' (t * c)) (idealSet Q₁) := by
    refine ⟨hC₀B₁, g₁, hB''B₁ hg₁B, hnotQ₁ g₁ hg₁B hg₁Q, ?_⟩
    rw [hcomm]
    have h1 : IsEtaleOver C₀ (awayE C' (t * c)) := by
      rw [← hswap]
      exact isEtaleOver_awayE C₀ (u * v) (C₀.mul_mem huC₀ hvC₀) (mul_ne_zero hu0 hv0)
    exact CoarseIdeal.isEtaleOver_trans h1 (CoarseIdeal.isEtaleOver_awayE hEtg₁ hgC' hg0)
  refine ⟨awayE B'' (t * c), Q₁, hB''B₁, hB₁n, hQ₁, htr₁, hEt₁, hzB₁, A₀, C₀, hA₀, hA₀Y, hy'A₀,
    hRA'.trans hA'C₀, hC₀int, hC₀B₁, hEtC₀, ?_⟩
  exact IntermediateField.adjoin_le_iff.2 (fun x hx => hC₀L x hx)

theorem normalizationLocalAfterConjugateEtale_of_alongEtale [Desingularization.PerfectBaseField k] (hZE : NormalizationLocalAlongEtale K) : NormalizationLocalAfterConjugateEtale K X π := by
  intro hX Y hYm y' hy' C P hCn hP hlo hzC σ B'' Q'' hσC hB''n hQ'' hPQ hEt
  obtain ⟨W, hWm, hYW⟩ := hYm
  have hYv : IsNormalVariety Y := isNormalVariety_of_openIn_model hX hWm hYW ⟨y', hy'⟩
  have hP'p : (autImageIdeal K σ P).IsPrime := Ideal.IsPrime.comap _
  have hmemP' : ∀ b : autImage K σ C, b ∈ autImageIdeal K σ P ↔ (b : E) ∈ idealSet Q'' := by
    intro b
    show autImageSymm K σ C b ∈ P ↔ _
    have hb : σ ((autImageSymm K σ C b : C) : E) = b := σ.apply_symm_apply _
    rw [← hPQ (autImageSymm K σ C b), hb]
  have hO'eq : locE (autImage K σ C) (autImageIdeal K σ P) = autImage K σ (locE C P) := locE_autImage_eq_autImage_locE K σ hP
  obtain ⟨M, hM, hzCeq⟩ := hzC
  have hzC' : ∃ M' : Ideal (integralClosureIn K y' (IntermediateField.adjoin k ((autImage K σ C : Subalgebra k E) : Set E))),
      M'.IsMaximal ∧ locE (autImage K σ C) (autImageIdeal K σ P) =
        locE (integralClosureIn K y' (IntermediateField.adjoin k ((autImage K σ C : Subalgebra k E) : Set E))) M' := by
    rw [integralClosureIn_adjoin_autImage K σ y' C]
    exact ⟨autImageIdeal K σ M, autImageIdeal_isMaximal K σ hM, by rw [hO'eq, locE_autImage_eq_autImage_locE K σ hM.isPrime, hzCeq]⟩
  obtain ⟨M', hM', hO'D⟩ := hzC'
  have hloC' : Dominates (locE (autImage K σ C) (autImageIdeal K σ P)) (Statement.mapToExtension K y') := by
    rw [hO'eq]; exact dominates_toE_autImage K σ y' hlo
  exact exists_etale_normalizationLocal_of_fg_isEtaleOverAt K hZE hYv hy' (hCn.1.map (σ.toAlgHom.restrictScalars k)) hP'p hloC' hM' hO'D hσC hB''n hQ''
    hmemP' hEt

end Foliation.AllRanks.Global.FieldCriterion

end
