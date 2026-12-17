import Foliation.AllRanks.Resolution.BlowupFieldModule
import Foliation.AllRanks.Resolution.DerivationsOnPolynomials

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

def derivationOfAddLeibniz {A : Type*} [CommRing A] (δ : A → A) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) : IntDerivation A where
  toFun := δ
  map_add' := hadd
  map_smul' z a := by
    have := map_zsmul (AddMonoidHom.mk' δ hadd) z a
    simpa using this
  map_one_eq_zero' := by
    have := hmul 1 1
    simp only [mul_one] at this
    linear_combination -this
  leibniz' a b := by
    show δ (a * b) = a • δ b + b • δ a
    simp only [smul_eq_mul]; exact hmul a b

lemma derivationOfAddLeibniz_apply {A : Type*} [CommRing A] (δ : A → A) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a) (a : A) : derivationOfAddLeibniz δ hadd hmul a = δ a := rfl

def derivationRestrictToSubalgebra {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A) (δ : A → A)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a)
    (hS : ∀ a ∈ S, δ a ∈ S) : IntDerivation S :=
  derivationOfAddLeibniz (fun a => ⟨δ a, hS a a.2⟩) (fun a b => Subtype.ext (hadd a b))
    (fun a b => Subtype.ext (hmul a b))

lemma derivationRestrictToSubalgebra_coe {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (S : Subalgebra R A)
    (δ : A → A) (hadd : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a)
    (hS : ∀ a ∈ S, δ a ∈ S) (a : S) : ((derivationRestrictToSubalgebra S δ hadd hmul hS a : S) : A) = δ a := rfl

lemma intDerivation_zero_apply {A : Type*} [CommRing A] (a : A) : (0 : IntDerivation A) a = 0 := rfl

lemma datum_act_brk_of_commutator_eq_sum {A : Type*} [CommRing A] {r : ℕ} (Dt : Fin r → IntDerivation A)
    (c : Fin r → Fin r → Fin r → A)
    (h : ∀ i j g, Dt i (Dt j g) - Dt j (Dt i g) = ∑ k, c i j k * Dt k g) (a b : Fin r → A) (g : A) :
    (⟨r, Dt, c, ⊥⟩ : DerivationDatum A).action ((⟨r, Dt, c, ⊥⟩ : DerivationDatum A).bracket a b) g =
      (⟨r, Dt, c, ⊥⟩ : DerivationDatum A).action a ((⟨r, Dt, c, ⊥⟩ : DerivationDatum A).action b g) -
      (⟨r, Dt, c, ⊥⟩ : DerivationDatum A).action b ((⟨r, Dt, c, ⊥⟩ : DerivationDatum A).action a g) :=
  act_brk_of_commutators (⟨r, Dt, c, ⊥⟩ : DerivationDatum A) h a b g

variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank} {v : List ℚ}
  (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway)

lemma isActionExtension_commutator_eq_sum (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (i j : Fin Δ.rank) (g : ci.AdjoinRadicalAway) :
    Dt i (Dt j g) - Dt j (Dt i g) = ∑ k, ci.toAdjoinRadicalAway (Δ.structConst i j k) * Dt k g := by
  let E : IntDerivation ci.AdjoinRadicalAway := derivationOfAddLeibniz
    (fun g => Dt i (Dt j g) - Dt j (Dt i g) - ∑ k, ci.toAdjoinRadicalAway (Δ.structConst i j k) * Dt k g)
    (fun a b => by
      simp only [intDerivation_map_add, mul_add, Finset.sum_add_distrib]; ring)
    (fun a b => by
      simp only [BlowupChartRing.der_mul, intDerivation_map_add]
      have : ∑ k, ci.toAdjoinRadicalAway (Δ.structConst i j k) * (a * Dt k b + b * Dt k a) =
          a * ∑ k, ci.toAdjoinRadicalAway (Δ.structConst i j k) * Dt k b + b * ∑ k, ci.toAdjoinRadicalAway (Δ.structConst i j k) * Dt k a := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [this]; ring)
  have hE0 : E = 0 := by
    apply BlowupChartRing.der_ext_of_ι ci (hyp_isUnit_natCast hH) (hyp_one_le_weight hH) (hyp_one_le_order hH)
    intro f
    rw [derivationOfAddLeibniz_apply, intDerivation_zero_apply]
    simp only [isActionExtension_apply_ι Δ ci Dt hE]
    have hc := commutators_of_act_brk Δ hH.1.2.2 i j f
    rw [← _root_.map_sub, hc, _root_.map_sum]
    simp only [_root_.map_mul, sub_self]
  have := congrArg (fun D : IntDerivation ci.AdjoinRadicalAway => D g) hE0
  simp only [E, derivationOfAddLeibniz_apply, intDerivation_zero_apply] at this
  exact sub_eq_zero.mp this

lemma actionLocal_bracketLocal_eq_commutator_of_isActionExtension (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (a b : Fin Δ.rank → ci.AdjoinRadicalAway) (g : ci.AdjoinRadicalAway) :
    ci.actionLocal Dt (ci.bracketLocal Δ rfl Dt a b) g =
      ci.actionLocal Dt a (ci.actionLocal Dt b g) - ci.actionLocal Dt b (ci.actionLocal Dt a g) := by
  have h := datum_act_brk_of_commutator_eq_sum Dt (fun i j k => ci.toAdjoinRadicalAway (Δ.structConst i j k)) (isActionExtension_commutator_eq_sum Dt hH hE) a b g
  have hb : ci.bracketLocal Δ rfl Dt a b = (⟨Δ.rank, Dt, fun i j k => ci.toAdjoinRadicalAway (Δ.structConst i j k), ⊥⟩ : DerivationDatum ci.AdjoinRadicalAway).bracket a b := by
    funext k
    simp only [BlowupChartData.bracketLocal, DerivationDatum.bracket, Fin.cast_eq_self]
    rfl
  rw [hb]
  exact h

lemma bracketLocal_kummerRootPowSmulField (hE : ci.IsActionExtension Δ rfl Dt) (e f : ℕ) (η ζ : Fin Δ.rank → M) :
    ci.bracketLocal Δ rfl Dt (kummerRootPowSmulField ci e η) (kummerRootPowSmulField ci f ζ) =
      (ci.radical ^ e * ci.radical ^ f) • ci.fieldToLocal (Δ.bracket η ζ) +
      ci.actionLocal Dt (kummerRootPowSmulField ci e η) (ci.radical ^ f) • ci.fieldToLocal ζ -
      ci.actionLocal Dt (kummerRootPowSmulField ci f ζ) (ci.radical ^ e) • ci.fieldToLocal η := by
  funext k
  have h1 : ci.actionLocal Dt (kummerRootPowSmulField ci e η) (kummerRootPowSmulField ci f ζ k) =
      ci.radical ^ f * (ci.radical ^ e * ci.toAdjoinRadicalAway (Δ.action η (ζ k))) + ci.toAdjoinRadicalAway (ζ k) * ci.actionLocal Dt (kummerRootPowSmulField ci e η) (ci.radical ^ f) := by
    rw [show kummerRootPowSmulField ci f ζ k = ci.radical ^ f * ci.toAdjoinRadicalAway (ζ k) from rfl, actionLocal_apply_mul, actionLocal_kummerRootPowSmulField_ι Δ ci Dt hE]
  have h2 : ci.actionLocal Dt (kummerRootPowSmulField ci f ζ) (kummerRootPowSmulField ci e η k) =
      ci.radical ^ e * (ci.radical ^ f * ci.toAdjoinRadicalAway (Δ.action ζ (η k))) + ci.toAdjoinRadicalAway (η k) * ci.actionLocal Dt (kummerRootPowSmulField ci f ζ) (ci.radical ^ e) := by
    rw [show kummerRootPowSmulField ci e η k = ci.radical ^ e * ci.toAdjoinRadicalAway (η k) from rfl, actionLocal_apply_mul, actionLocal_kummerRootPowSmulField_ι Δ ci Dt hE]
  have h3 : (∑ i, ∑ j, kummerRootPowSmulField ci e η i * kummerRootPowSmulField ci f ζ j * ci.toAdjoinRadicalAway (Δ.structConst i j k)) =
      ci.radical ^ e * ci.radical ^ f * ∑ i, ∑ j, ci.toAdjoinRadicalAway (η i) * ci.toAdjoinRadicalAway (ζ j) * ci.toAdjoinRadicalAway (Δ.structConst i j k) := by
    simp only [kummerRootPowSmulField, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  simp only [BlowupChartData.bracketLocal, Fin.cast_eq_self]
  rw [h3, h1, h2]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, BlowupChartData.fieldToLocal, DerivationDatum.bracket,
    _root_.map_add, _root_.map_sub, _root_.map_sum, _root_.map_mul]
  ring

lemma actionLocal_radical_pow_of_actionLocal_radical_eq_mul (ξ : Fin Δ.rank → ci.AdjoinRadicalAway) {m : ci.AdjoinRadicalAway} (hm : ci.actionLocal Dt ξ ci.radical = ci.radical * m)
    (f : ℕ) : ci.actionLocal Dt ξ (ci.radical ^ f) = ci.radical ^ f * ((f : ci.AdjoinRadicalAway) * m) := by
  rw [actionLocal_apply_pow, hm]
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf; simp
  · have : ci.radical ^ f = ci.radical ^ (f - 1) * ci.radical := by rw [← pow_succ]; congr 1; omega
    rw [this]; ring

lemma bracketLocal_chartBasis_mem_chartFields (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (i j : Fin (ci.numContacts + ci.complementRank)) :
    ci.bracketLocal Δ rfl Dt (ci.chartBasis i) (ci.chartBasis j) ∈ ci.chartFields := by
  obtain ⟨_, mi, hmi, ei⟩ := actionLocal_chartBasis_preserves_chartRing_and_radical_dvd Dt hH hE i
  obtain ⟨_, mj, hmj, ej⟩ := actionLocal_chartBasis_preserves_chartRing_and_radical_dvd Dt hH hE j
  rw [chartBasis_eq_kummerRootPowSmulField] at ei ej
  rw [chartBasis_eq_kummerRootPowSmulField, chartBasis_eq_kummerRootPowSmulField, bracketLocal_kummerRootPowSmulField Dt hE]
  refine sub_mem (add_mem ?_ ?_) ?_
  ·
    have hG : Δ.bracket (blowupBasisField ci i) (blowupBasisField ci j) ∈ Δ.fieldsVanishingOn ci.contactList := by
      intro y hy
      simp only [BlowupChartData.contactList, List.mem_reverse, List.mem_ofFn] at hy
      obtain ⟨m, rfl⟩ := hy
      rw [hH.1.2.2]
      have z : ∀ (η : Fin Δ.rank → M) (y : M), (y = 0 ∨ y = 1) → Δ.action η y = 0 := by
        intro η y hy
        rcases hy with rfl | rfl
        · exact act_zero_right Δ η
        · exact act_one_right Δ η
      rw [z _ _ (act_blowupBasisField_x_eq_zero_or_one hH j m), z _ _ (act_blowupBasisField_x_eq_zero_or_one hH i m), sub_zero]
    have := complementSpan_le_chartFields ci (fieldToLocal_mem_complementSpan_of_mem_G_contacts hH _ hG)
    have h2 := Submodule.smul_mem ci.chartFields
      (⟨_, mul_mem (pow_mem ci.radical_mem_chartRing (blowupBasisExponent ci i)) (pow_mem ci.radical_mem_chartRing (blowupBasisExponent ci j))⟩ : ci.chartRing) this
    rwa [smul_chartRing_eq_coe_smul] at h2
  · rw [actionLocal_radical_pow_of_actionLocal_radical_eq_mul Dt _ ei]
    have heq : (ci.radical ^ blowupBasisExponent ci j * ((blowupBasisExponent ci j : ci.AdjoinRadicalAway) * mi)) • ci.fieldToLocal (blowupBasisField ci j) =
        ((blowupBasisExponent ci j : ci.AdjoinRadicalAway) * mi) • ci.chartBasis j := by
      rw [chartBasis_eq_kummerRootPowSmulField]; funext t; simp [kummerRootPowSmulField, BlowupChartData.fieldToLocal]; ring
    rw [heq]
    exact smul_chartBasis_mem_chartFields ci (mul_mem (natCast_mem _ _) hmi) j
  · rw [actionLocal_radical_pow_of_actionLocal_radical_eq_mul Dt _ ej]
    have heq : (ci.radical ^ blowupBasisExponent ci i * ((blowupBasisExponent ci i : ci.AdjoinRadicalAway) * mj)) • ci.fieldToLocal (blowupBasisField ci i) =
        ((blowupBasisExponent ci i : ci.AdjoinRadicalAway) * mj) • ci.chartBasis i := by
      rw [chartBasis_eq_kummerRootPowSmulField]; funext t; simp [kummerRootPowSmulField, BlowupChartData.fieldToLocal]; ring
    rw [heq]
    exact smul_chartBasis_mem_chartFields ci (mul_mem (natCast_mem _ _) hmj) i

def blowupChartStructureConstants (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (i j : Fin (ci.numContacts + ci.complementRank)) :
    Fin (ci.numContacts + ci.complementRank) → ci.chartRing :=
  Classical.choose ((Submodule.mem_span_range_iff_exists_fun ci.chartRing).mp (bracketLocal_chartBasis_mem_chartFields Dt hH hE i j))

lemma blowupChartStructureConstants_spec (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (i j : Fin (ci.numContacts + ci.complementRank)) :
    ∑ l, ((blowupChartStructureConstants Dt hH hE i j l : ci.chartRing) : ci.AdjoinRadicalAway) • ci.chartBasis l = ci.bracketLocal Δ rfl Dt (ci.chartBasis i) (ci.chartBasis j) := by
  have := Classical.choose_spec
    ((Submodule.mem_span_range_iff_exists_fun ci.chartRing).mp (bracketLocal_chartBasis_mem_chartFields Dt hH hE i j))
  simp only [smul_chartRing_eq_coe_smul] at this
  exact this

def blowupChartDatum (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) : DerivationDatum ci.chartRing where
  rank := ci.numContacts + ci.complementRank
  derivation j := derivationRestrictToSubalgebra ci.chartRing (ci.actionLocal Dt (ci.chartBasis j)) (actionLocal_apply_add ci Dt _) (actionLocal_apply_mul ci Dt _)
             (actionLocal_chartBasis_preserves_chartRing_and_radical_dvd Dt hH hE j).1
  structConst := blowupChartStructureConstants Dt hH hE
  ideal := ci.chartIdeal Δ

lemma blowupChartDatum_derivation_coe (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (j : Fin (ci.numContacts + ci.complementRank)) (f : ci.chartRing) :
    (((blowupChartDatum Dt hH hE).derivation j f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis j) f := rfl

lemma blowupChartDatum_isChartDatum (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) :
    ci.IsChartDatum Δ rfl Dt (blowupChartDatum Dt hH hE) := by
  refine ⟨rfl, fun i f => ?_, fun i j => ?_, rfl⟩
  · simp only [Fin.cast_eq_self]; rfl
  · simp only [Fin.cast_eq_self]
    exact (blowupChartStructureConstants_spec Dt hH hE i j).symm

lemma fg_chartRing_of_blowupChartData : ci.chartRing.FG := by
  classical
  refine Subalgebra.fg_def.2 ⟨_, ?_, rfl⟩
  refine (Set.finite_singleton _).union ?_
  refine ((ci.idealGens.map (fun q => ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ)))).toFinset.finite_toSet).subset ?_
  rintro y ⟨q, hq, rfl⟩
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
  exact ⟨q, hq, rfl⟩

lemma blowupChartDatum_isLieDatum (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) : (blowupChartDatum Dt hH hE).IsLieDatum := by
  refine ⟨?_, ?_, ?_⟩
  · have : IsNoetherianRing M := hH.1.1
    exact isNoetherianRing_of_fg fg_chartRing_of_blowupChartData
  · intro n hn
    have := (hyp_isUnit_natCast hH n hn).map (algebraMap M ci.chartRing)
    simpa using this
  · apply act_brk_of_commutators
    intro i j f
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, blowupChartDatum_derivation_coe]
    change ci.actionLocal Dt (ci.chartBasis i) (ci.actionLocal Dt (ci.chartBasis j) f) - ci.actionLocal Dt (ci.chartBasis j) (ci.actionLocal Dt (ci.chartBasis i) f) =
      ((∑ k, (blowupChartDatum Dt hH hE).structConst i j k * (blowupChartDatum Dt hH hE).derivation k f : ci.chartRing) : ci.AdjoinRadicalAway)
    rw [← actionLocal_bracketLocal_eq_commutator_of_isActionExtension Dt hH hE, ← blowupChartStructureConstants_spec Dt hH hE i j, actionLocal_sum_field, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [actionLocal_smul_field, Subalgebra.coe_mul, blowupChartDatum_derivation_coe]
    rfl

end

open Resolution in
theorem blowupChartIsDatum : AnyUniverse.BlowupChartIsDatum.{u} := by
  intro M _ Δ r hr ci v hH Dt hE
  subst hr
  refine ⟨⟨blowupChartDatum Dt hH hE, blowupChartDatum_isChartDatum Dt hH hE, blowupChartDatum_isLieDatum Dt hH hE⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro η hη
    exact (actionLocal_chartFields_preserves_chartRing_and_radical_dvd Dt hH hE η hη).2
  · intro j η hη
    have h := kummerRootPowSmulField_mem_chartFields_of_hasDegree hH (ci.scaledWeight j) η (hyp_hasDegree_wa_div_weight_of_mem_G_take hH j η hη)
    have e : (fun i => ci.radical ^ ci.scaledWeight j * ci.toAdjoinRadicalAway (η (Fin.cast rfl.symm i))) = kummerRootPowSmulField ci (ci.scaledWeight j) η := by
      funext i; simp [kummerRootPowSmulField]
    rw [e]; exact h
  · intro η hη
    have h := complementSpan_le_chartFields ci (fieldToLocal_mem_complementSpan_of_mem_G_contacts hH η hη)
    have e : (fun i => ci.toAdjoinRadicalAway (η (Fin.cast rfl.symm i))) = ci.fieldToLocal η := by
      funext i; simp [BlowupChartData.fieldToLocal]
    rw [e]; exact h
  · intro c θ hθ
    exact sum_Y_add_mem_chartFields_iff_coeff_mem_radical_pow_chartRing Dt hH hE c θ hθ
  · intro l
    apply BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr ci (hyp_one_le_weight hH) (n := (ci.scaledWeight l : ℤ))
    simpa using hyp_x_mem_Jr_wa_div_weight hH l

end Foliation.AllRanks.Resolution
