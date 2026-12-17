import LargeCharacteristic.Invariant.Defs
import Mathlib.FieldTheory.IsSepClosed
import LargeCharacteristic.Invariant.ReductionConst
import LargeCharacteristic.PBasisExistence
import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.TaylorExistence
import LargeCharacteristic.Invariant.PointPower
import LargeCharacteristic.LimitLemma.FineHasse

noncomputable section

namespace LargeCharacteristic

open scoped BigOperators

theorem reductionW0_ideal_le_pow {σ K : Type*} [Fintype σ] [Field K] (v : Centre σ K)
    (hw : ∀ s, v.w s ≤ 1) (l : ℕ) : v.ideal l ≤ seriesMaximalIdeal σ K ^ l := by
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  have hsum : l ≤ ∑ s, b s := by
    have h1 : exponentWeight v.w b ≤ ∑ s, (b s : ℝ) := by
      unfold exponentWeight
      exact Finset.sum_le_sum fun s _ => by
        have := v.nonneg s
        nlinarith [hw s, (Nat.cast_nonneg (b s) : (0 : ℝ) ≤ b s)]
    have h2 : (l : ℝ) ≤ ((∑ s, b s : ℕ) : ℝ) := by
      push_cast
      exact hb.trans h1
    exact_mod_cast h2
  have hmem : familyMonomial v.Y b ∈ seriesMaximalIdeal σ K ^ (∑ s, b s) := by
    rw [familyMonomial, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun s _ => Ideal.pow_mem_pow (v.isParameters.mem_maximalIdeal s) _
  exact Ideal.pow_le_pow_right hsum hmem

open Polynomial in

theorem reductionW0_eq_pow_minpoly {p : ℕ} [Fact p.Prime] {k κ : Type*} [Field k] [Field κ]
    [Algebra k κ] [CharP k p] [CharP κ p] [IsSepClosed k] {f : k[X]} (hf : f.Monic) {γ : κ}
    {μ : ℕ} (h : f.map (algebraMap k κ) = (X - C γ) ^ μ) (hμ : 0 < μ) :
    ∃ (e : ℕ) (a : k), minpoly k γ = X ^ (p ^ e) - C a ∧ γ ^ (p ^ e) = algebraMap k κ a ∧
      p ^ e ∣ μ ∧ f = (X ^ (p ^ e) - C a) ^ (μ / p ^ e) := by
  have hp := (Fact.out : p.Prime)
  have hint : IsIntegral k γ := ⟨f, hf, by rw [← eval_map, h]; simp [hμ.ne']⟩
  obtain ⟨e, g, hgsep, hge⟩ := exists_separable_of_irreducible (p := p) (minpoly.irreducible hint)
    hp.ne_zero
  have hgirr : Irreducible g :=
    of_irreducible_expand_pow (p := p) hp.ne_zero (hge ▸ minpoly.irreducible hint)
  have hgmon : g.Monic := (monic_expand_iff (pow_pos hp.pos e)).1 (hge ▸ minpoly.monic hint)
  obtain ⟨a₀, ha₀⟩ := IsSepClosed.exists_root g (degree_pos_of_irreducible hgirr).ne' hgsep
  have hg1 : g = X - C a₀ := by
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C a₀) hgmon (dvd_iff_isRoot.2 ha₀) ?_
    rw [natDegree_X_sub_C]
    exact (natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hgirr ha₀)).le
  have hmin : minpoly k γ = X ^ (p ^ e) - C a₀ := by
    rw [← hge, hg1, map_sub, expand_X, expand_C]
  have hγ : γ ^ (p ^ e) = algebraMap k κ a₀ := by
    have := minpoly.aeval k γ
    rw [hmin] at this
    simpa [sub_eq_zero] using this
  set q := p ^ e
  have hq : 0 < q := pow_pos hp.pos e
  have hQmap : (X ^ q - C a₀ : k[X]).map (algebraMap k κ) = (X - C γ) ^ q := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hγ, map_pow]
    exact (sub_pow_char_pow (X : κ[X]) (C γ) e (p := p)).symm
  refine ⟨e, a₀, hmin, hγ, ?_⟩
  suffices key : ∀ ν, ∀ f : k[X], f.Monic → f.map (algebraMap k κ) = (X - C γ) ^ ν →
      q ∣ ν ∧ f = (X ^ q - C a₀) ^ (ν / q) from key μ f hf h
  intro ν
  induction ν using Nat.strong_induction_on with
  | _ ν ih =>
    intro f hf h
    rcases Nat.eq_zero_or_pos ν with rfl | hν
    · refine ⟨dvd_zero q, ?_⟩
      apply map_injective (algebraMap k κ) (algebraMap k κ).injective
      rw [h]
      simp
    have hdvd : X ^ q - C a₀ ∣ f := by
      rw [← hmin]
      exact minpoly.dvd k γ (by rw [aeval_def, eval₂_eq_eval_map, h]; simp [hν.ne'])
    obtain ⟨f₁, rfl⟩ := hdvd
    have hQm : (X ^ q - C a₀ : k[X]).Monic := by
      rw [← hmin]
      exact minpoly.monic hint
    have hf₁ : f₁.Monic := hQm.of_mul_monic_left hf
    rw [Polynomial.map_mul, hQmap] at h
    have hdeg : q ≤ ν := by
      have := congrArg natDegree h
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero γ)) ((hf₁.map _).ne_zero),
        natDegree_pow, natDegree_pow, natDegree_X_sub_C] at this
      omega
    have h₁ : f₁.map (algebraMap k κ) = (X - C γ) ^ (ν - q) := by
      refine mul_left_cancel₀ (pow_ne_zero q (X_sub_C_ne_zero γ)) ?_
      rw [h, ← pow_add, Nat.add_sub_cancel' hdeg]
    obtain ⟨hd, hf₁eq⟩ := ih (ν - q) (by omega) f₁ hf₁ h₁
    obtain ⟨r, hr⟩ := hd
    have hν' : ν = q * (r + 1) := by rw [mul_add, mul_one, ← hr, Nat.sub_add_cancel hdeg]
    refine ⟨⟨r + 1, hν'⟩, ?_⟩
    rw [hf₁eq, hr, hν', Nat.mul_div_cancel_left _ hq, Nat.mul_div_cancel_left _ hq, pow_succ']

section Residue

open LimitLemma

variable {p m : ℕ} (S : Setting p m)

abbrev reductionW0_res : S.Lam →+* S.k :=
  (PowerSeries.constantCoeff (R := S.k)).comp (MvPowerSeries.constantCoeff (σ := Fin m))

abbrev reductionW0_ev : S.Lam →+* S.K' :=
  (MvPowerSeries.constantCoeff (σ := Fin m) (R := S.K')).comp S.io

theorem reductionW0_ev_isIntegral (g : S.Lam) :
    IsIntegral (PowerSeries S.k) (reductionW0_ev S g) := by
  rw [RingHom.comp_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact S.io_isExpansion.isIntegral_coeff g 0

abbrev reductionW0_toO' : S.k →+* integralClosure (PowerSeries S.k) S.K' :=
  (algebraMap (PowerSeries S.k) (integralClosure (PowerSeries S.k) S.K')).comp
    (PowerSeries.C (R := S.k))

theorem reductionW0_ev_sub_mem (g : S.Lam) :
    (⟨reductionW0_ev S g, reductionW0_ev_isIntegral S g⟩ : integralClosure (PowerSeries S.k) S.K') -
        reductionW0_toO' S (reductionW0_res S g) ∈
      @IsLocalRing.maximalIdeal _ _ S.integralClosure_isDiscreteValuationRing.1.toIsLocalRing := by
  have := S.integralClosure_isDiscreteValuationRing.1
  set h := g - MvPowerSeries.C (PowerSeries.C (reductionW0_res S g))
  have hh : PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff h) = 0 := by
    simp [h]
  have hsub : (⟨reductionW0_ev S g, reductionW0_ev_isIntegral S g⟩ :
      integralClosure (PowerSeries S.k) S.K') - reductionW0_toO' S (reductionW0_res S g) =
        ⟨reductionW0_ev S h, reductionW0_ev_isIntegral S h⟩ := by
    apply Subtype.ext
    simp [h, S.io_isExpansion.apply_C]
  rw [hsub, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  exact reductionConst_ev_nonunit S h hh v v.2 (congrArg Subtype.val hv)

end Residue

open Polynomial in

theorem reductionW0_taylor_coeff_ne_zero {p : ℕ} [Fact p.Prime] {k κ : Type*} [Field k] [Field κ]
    [CharP k p] (j : k →+* κ) {ι : Type*} {B : ι → k} (hB : IsPBasis p B) (i₀ : ι) {e : ℕ}
    {μ : ℕ} {γ : κ} (hγ : γ ^ (p ^ e) = j (B i₀)) :
    MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ (μ / p ^ e))
      ((((X ^ (p ^ e) - C (B i₀)) ^ (μ / p ^ e) : k[X]).map
        ((MvPowerSeries.map j).comp (taylorMap B {i₀}))).eval (MvPowerSeries.C γ)) ≠ 0 := by
  have hT := taylorMap_isTaylorMap_of_isPBasis hB ({i₀} : Set ι)
  have hTa : taylorMap B {i₀} (B i₀) =
      MvPowerSeries.C (B i₀) + MvPowerSeries.X ⟨i₀, Set.mem_singleton i₀⟩ :=
    hT.apply_of_mem i₀ (Set.mem_singleton i₀)
  set u : ({i₀} : Set ι) := ⟨i₀, Set.mem_singleton i₀⟩
  have hval : (((X ^ (p ^ e) - C (B i₀)) ^ (μ / p ^ e) : k[X]).map
      ((MvPowerSeries.map j).comp (taylorMap B {i₀}))).eval (MvPowerSeries.C γ) =
        (-MvPowerSeries.X u) ^ (μ / p ^ e) := by
    rw [Polynomial.map_pow, eval_pow, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      eval_sub, eval_pow, eval_X, eval_C, RingHom.comp_apply, hTa, map_add,
      MvPowerSeries.map_C, MvPowerSeries.map_X, ← map_pow, hγ]
    ring
  rw [hval, neg_pow, show ((-1 : MvPowerSeries ({i₀} : Set ι) κ)) ^ (μ / p ^ e) =
      MvPowerSeries.C ((-1 : κ) ^ (μ / p ^ e)) by simp, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_X_pow, if_pos rfl, mul_one]
  exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

open Polynomial in

theorem reductionW0_exists_pBasis_mem {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {e : ℕ} (he : 0 < e) {a : k} (hirr : Irreducible (X ^ (p ^ e) - C a : k[X])) :
    ∃ B : Set k, a ∈ B ∧ IsPBasis p (Subtype.val : B → k) := by
  have hp := (Fact.out : p.Prime)
  have hna : ∀ b : k, b ^ p ≠ a := by
    intro b hb
    apply not_irreducible_pow hp.one_lt.ne' (x := (X ^ (p ^ (e - 1)) - C b : k[X]))
    convert hirr using 1
    rw [sub_pow_char, ← pow_mul, ← pow_succ, Nat.sub_add_cancel he, ← map_pow, hb]
  have h0 : IsPIndependent p (Subtype.val : (∅ : Set k) → k) :=
    isPIndependent_of_isEmpty hp.ne_zero _
  have hnot : a ∉ PBasis.combSubfield (p := p) (Subtype.val : (∅ : Set k) → k) := by
    rintro ⟨c, -, hc⟩
    apply hna (c 0)
    rw [← hc, PBasis.combination, Finsupp.sum_eq_single 0
      (fun μ _ hμ => absurd (Subsingleton.elim μ 0) hμ)
      (fun _ => by simp [zero_pow hp.ne_zero]),
      PBasis.monomial_zero, mul_one]
  have hind := PBasis.isPIndependent_insert h0 hnot
  have hset : (insert a ∅ : Set k) = {a} := by ext; simp
  rw [hset] at hind
  obtain ⟨B, hsub, hB⟩ := PBasis.exists_isPBasis_superset hind
  exact ⟨B, hsub rfl, hB⟩

section Derivation

open LimitLemma Polynomial

variable {p m : ℕ} {ι : Type*}

theorem reductionW0_res_pBasisDeriv (S : Setting p m) {β : Type*} (B : β → S.k) (i₀ : β) (l : ℕ)
    (g : S.Lam) :
    reductionW0_res S (S.pBasisDeriv B i₀ l g) =
      MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
        (taylorMap B {i₀} (reductionW0_res S g)) := by
  simp only [reductionW0_res, RingHom.comp_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [show MvPowerSeries.coeff 0 (S.pBasisDeriv B i₀ l g) = PowerSeries.mk fun m =>
      MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
        (taylorMap B {i₀} (PowerSeries.coeff m (MvPowerSeries.coeff 0 g))) from rfl,
    PowerSeries.coeff_mk]

theorem reductionW0_sum_ev_eq_zero [Fact p.Prime] (S : Setting p m) (F : MonicSystem S.Lam ι)
    (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) (i : ι) {β : Type*} {B : β → S.k}
    (hB : IsPBasis p B) (i₀ : β) (l : ℕ) (hl : l < F.deg) :
    ∑ n ∈ (F.f i).support, reductionW0_ev S (S.pBasisDeriv B i₀ l ((F.f i).coeff n)) *
      MvPowerSeries.constantCoeff (c i) ^ n = 0 := by
  have hX : S.IsCoordinates (MvPowerSeries.X : Fin m → S.Lam) := by
    unfold Setting.IsCoordinates
    simp only [Setting.red, MvPowerSeries.map_X]
    exact isParameters_X
  obtain ⟨TrB, hTr0, -, hTrio, -, -⟩ := S.exists_pBasisTranslation hB i₀ hX AlgEquiv.refl
    (fun _ => rfl)
  let T : S.BB[X] →+* PowerSeries (S.BB[X]) :=
    eval₂RingHom ((PowerSeries.map (Polynomial.C (R := S.BB))).comp TrB) (PowerSeries.C Polynomial.X)
  have hT0 : ∀ P, PowerSeries.constantCoeff (T P) = P := by
    have h : (PowerSeries.constantCoeff).comp T = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro b
        simp only [T, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, RingHom.id_apply]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hTr0]
      · simp [T]
    exact fun P => RingHom.congr_fun h P
  set nn : Ideal S.BB[X] :=
    Ideal.map Polynomial.C (seriesMaximalIdeal (Fin m) S.K') ⊔ Ideal.span {X - Polynomial.C (c i)}
  have hP : (F.f i).map S.io ∈ nn ^ F.deg :=
    pointPower_mem_pow _ ((F.map S.io).monic i) (c i) ((F.map S.io).natDegree_eq i)
      (fun l h1 h2 => reductionW0_ideal_le_pow S.centre hadm.1 l (hadm.2 i l h1 h2))
  have hcoef : PowerSeries.coeff l (T ((F.f i).map S.io)) ∈ nn :=
    Ideal.pow_le_self (by omega) (pointPower_coeff_mem nn T hT0 hP l)
  let E : S.BB[X] →+* S.K' := eval₂RingHom MvPowerSeries.constantCoeff
    (MvPowerSeries.constantCoeff (c i))
  have hE : nn ≤ RingHom.ker E := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) (Ideal.span_le.2 ?_)
    · simp [E, mem_seriesMaximalIdeal.1 hx]
    · rintro _ rfl
      simp [E]
  have h0 := hE hcoef
  rw [RingHom.mem_ker] at h0
  rw [← h0]
  conv_rhs => rw [(F.f i).as_sum_support_C_mul_X_pow]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, map_sum,
    map_mul, map_pow]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [T, E, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply, hTrio]
  rw [← map_pow (PowerSeries.C (R := S.BB[X])) X n, PowerSeries.coeff_mul_C, PowerSeries.coeff_map,
    PowerSeries.coeff_map, PowerSeries.coeff_mk, eval₂_mul, eval₂_C, eval₂_X_pow]
  rfl

end Derivation

section Assembly

open LimitLemma Polynomial

variable {p m : ℕ} {ι : Type*}

theorem reductionW0_isLocalRing (S : Setting p m) :
    IsLocalRing (integralClosure (PowerSeries S.k) S.K') :=
  S.integralClosure_isDiscreteValuationRing.1.toIsLocalRing

attribute [local instance] reductionW0_isLocalRing

theorem reductionW0_residue_ev (S : Setting p m) (g : S.Lam) :
    IsLocalRing.residue _ (⟨reductionW0_ev S g, reductionW0_ev_isIntegral S g⟩ :
        integralClosure (PowerSeries S.k) S.K') =
      IsLocalRing.residue _ (reductionW0_toO' S (reductionW0_res S g)) := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact reductionW0_ev_sub_mem S g

theorem reductionW0_eq_pow [Fact p.Prime] (S : Setting p m) (F : MonicSystem S.Lam ι)
    (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) (i : ι) :
    ∃ cbar : S.k, (F.f i).map (reductionW0_res S) = (X - C cbar) ^ F.deg := by
  have hp := (Fact.out : p.Prime)
  set O' := integralClosure (PowerSeries S.k) S.K'
  let ρ := IsLocalRing.residue O'
  let resK : S.k →+* IsLocalRing.ResidueField O' := ρ.comp (reductionW0_toO' S)
  have hc0 := reductionConst_isIntegral S F c hadm i
  set c₀ := MvPowerSeries.constantCoeff (c i)
  set γ := ρ ⟨c₀, hc0⟩
  set fbar := (F.f i).map (reductionW0_res S)
  have hfm : fbar.Monic := (F.monic i).map _
  have hQ := reductionConst_map_eq_pow S.centre ((F.map S.io).monic i)
    ((F.map S.io).natDegree_eq i) (c i) (fun l h1 h2 => hadm.2 i l h1 h2)
  have hres : ∀ g : S.Lam, ρ ⟨reductionW0_ev S g, reductionW0_ev_isIntegral S g⟩ =
      resK (reductionW0_res S g) := fun g => reductionW0_residue_ev S g
  have hmap : fbar.map resK = (X - C γ) ^ F.deg := by
    set Q' : O'[X] := (X - C ⟨c₀, hc0⟩) ^ F.deg
    have hQ' : Q'.map (algebraMap O' S.K') = (X - C c₀) ^ F.deg := by simp [Q']
    have hQmap : Q'.map ρ = (X - C γ) ^ F.deg := by simp [Q', γ]
    rw [← hQmap]
    ext n
    rw [coeff_map, coeff_map, coeff_map, ← hres]
    congr 1
    apply Subtype.ext
    have h1 := congrArg (fun P => P.coeff n) hQ
    have h2 := congrArg (fun P => P.coeff n) hQ'
    simp only [coeff_map, MonicSystem.map_f, MonicSystem.map_deg] at h1 h2
    change reductionW0_ev S ((F.f i).coeff n) = _
    rw [show reductionW0_ev S ((F.f i).coeff n) =
      MvPowerSeries.constantCoeff (S.io ((F.f i).coeff n)) from rfl, h1, ← h2]
    rfl
  have hcharκ : CharP (IsLocalRing.ResidueField O') p :=
    (RingHom.charP_iff_charP resK p).1 inferInstance
  let _ : Algebra S.k (IsLocalRing.ResidueField O') := resK.toAlgebra
  obtain ⟨e, a, hmin, hγa, hq, hfbar⟩ := reductionW0_eq_pow_minpoly hfm hmap F.deg_pos
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact ⟨a, by simpa using hfbar⟩
  exfalso
  have hint : IsIntegral S.k γ := ⟨fbar, hfm, by
    rw [← eval_map]
    change eval γ (fbar.map resK) = 0
    rw [hmap]
    simp [F.deg_pos.ne']⟩
  have hirr : Irreducible (X ^ (p ^ e) - C a : S.k[X]) := hmin ▸ minpoly.irreducible hint
  obtain ⟨Bs, haB, hB⟩ := reductionW0_exists_pBasis_mem he hirr
  let i₀ : Bs := ⟨a, haB⟩
  have hvan : ∀ l < F.deg, MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
      ((fbar.map ((MvPowerSeries.map resK).comp (taylorMap (Subtype.val : Bs → S.k) {i₀}))).eval
        (MvPowerSeries.C γ)) = 0 := by
    intro l hl
    have h0 := reductionW0_sum_ev_eq_zero S F c hadm i hB i₀ l hl
    have h0' : (∑ n ∈ (F.f i).support,
        (⟨reductionW0_ev S (S.pBasisDeriv Subtype.val i₀ l ((F.f i).coeff n)),
          reductionW0_ev_isIntegral S _⟩ : O') * ⟨c₀, hc0⟩ ^ n) = 0 := by
      apply Subtype.ext
      simpa using h0
    have h1 := congrArg ρ h0'
    simp only [map_sum, map_mul, map_pow, hres, map_zero, reductionW0_res_pBasisDeriv] at h1
    rw [Polynomial.map_map, eval_map, eval₂_eq_sum, Polynomial.sum_def]
    rw [map_sum]
    refine (Finset.sum_congr rfl fun n _ => ?_).trans h1
    rw [← map_pow, MvPowerSeries.coeff_mul_C]
    simp only [RingHom.comp_apply, MvPowerSeries.coeff_map]
    rfl
  apply reductionW0_taylor_coeff_ne_zero resK hB i₀ (e := e) (μ := F.deg) hγa
  rw [show (Subtype.val i₀ : S.k) = a from rfl, ← hfbar]
  exact hvan _ (Nat.div_lt_self F.deg_pos (Nat.one_lt_pow he.ne' hp.one_lt))

end Assembly

end LargeCharacteristic

end
