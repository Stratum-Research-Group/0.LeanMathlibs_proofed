import Desingularization.LogResolution.FFiniteResolution.GroundChange.FlowParameterNorm
import Desingularization.LogResolution.ContractionFlows.TaylorSubstitution
import Desingularization.LogResolution.ContractionFlows.OrthonormalPBasisMap
import Desingularization.LogResolution.ContractionFlows.NormalFormPBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace LeadingUnitIndex

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_coeff_mul_le_one {f g : MvPowerSeries σ Q} (hf : ∀ I, ‖coeff I f‖ ≤ 1) (hg : ∀ I, ‖coeff I g‖ ≤ 1)
    (I : σ →₀ ℕ) : ‖coeff I (f * g)‖ ≤ 1 := by
  classical
  rw [coeff_mul]
  exact norm_sum_le_one _ _ fun x _ => by
    rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma norm_coeff_pow_le_one {f : MvPowerSeries σ Q} (hf : ∀ I, ‖coeff I f‖ ≤ 1) :
    ∀ (n : ℕ) (I : σ →₀ ℕ), ‖coeff I (f ^ n)‖ ≤ 1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro I
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ n ih => intro I; rw [pow_succ]; exact norm_coeff_mul_le_one ih hf I

lemma coeff_pow_eq_zero_of_degree_lt {A : MvPowerSeries σ Q} (hA : constantCoeff A = 0) :
    ∀ (n : ℕ) (I : σ →₀ ℕ), I.degree < n → coeff I (A ^ n) = 0 := by
  classical
  intro n
  induction n with
  | zero => intro I h; omega
  | succ n ih =>
    intro I hI
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h2 : x.2 = 0
    · rw [h2, coeff_zero_eq_constantCoeff_apply, hA, mul_zero]
    · have h3 : I.degree = x.1.degree + x.2.degree := by rw [← hx, map_add]
      have h4 : x.2.degree ≠ 0 := fun h => h2 ((Finsupp.degree_eq_zero_iff _).1 h)
      rw [ih _ (by omega), zero_mul]

variable (mo : MonomialOrder σ)

lemma mul_lt_one_of_nonneg_of_lt_one_of_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right ha0 hb) ha

lemma add_lt_add_of_lt_of_le {a b c d : mo.syn} (h1 : c < a) (h2 : d ≤ b) : c + d < a + b := by
  refine lt_of_le_of_ne (add_le_add h1.le h2) fun h => ?_
  have e1 : c + d ≤ c + b := add_le_add le_rfl h2
  have e2 : c + b ≤ a + b := add_le_add h1.le le_rfl
  have : c + b = a + b := le_antisymm e2 (h ▸ e1)
  exact h1.ne (add_right_cancel this)

def IsLeadingUnitIndex (f : MvPowerSeries σ Q) (K : σ →₀ ℕ) : Prop :=
  (∀ I, ‖coeff I f‖ ≤ 1) ∧ ‖coeff K f‖ = 1 ∧ ∀ I, mo.toSyn I < mo.toSyn K → ‖coeff I f‖ < 1

lemma isLeadingUnitIndex_one : IsLeadingUnitIndex mo (1 : MvPowerSeries σ Q) 0 := by
  classical
  refine ⟨fun I => ?_, by rw [coeff_one, if_pos rfl, norm_one], fun I hI => ?_⟩
  · rw [coeff_one]; split_ifs <;> simp
  · exfalso
    rw [map_zero, ← MonomialOrder.bot_eq_zero] at hI
    exact not_lt_bot hI

lemma isLeadingUnitIndex_mul {f g : MvPowerSeries σ Q} {K L : σ →₀ ℕ} (hf : IsLeadingUnitIndex mo f K) (hg : IsLeadingUnitIndex mo g L) :
    IsLeadingUnitIndex mo (f * g) (K + L) := by
  classical
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have small : ∀ x : (σ →₀ ℕ) × (σ →₀ ℕ), (mo.toSyn x.1 < mo.toSyn K ∨ mo.toSyn x.2 < mo.toSyn L) →
      ‖coeff x.1 f * coeff x.2 g‖ < 1 := by
    rintro x (h | h)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_of_le_one (norm_nonneg _) (hf3 _ h) (hg1 _)
    · rw [norm_mul]
      calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ ≤ 1 * ‖coeff x.2 g‖ :=
            mul_le_mul_of_nonneg_right (hf1 _) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hg3 _ h
  refine ⟨norm_coeff_mul_le_one hf1 hg1, ?_, fun I hI => ?_⟩
  · have hmemKL : ((K, L) : (σ →₀ ℕ) × (σ →₀ ℕ)) ∈ Finset.HasAntidiagonal.antidiagonal (K + L) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmemKL]
    have hrest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (K + L)).erase (K, L), coeff x.1 f * coeff x.2 g‖ < 1 := by
      refine ContractingPolydiscCoeff.norm_sum_lt _ _ zero_lt_one fun x hx => small x ?_
      obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases lt_trichotomy (mo.toSyn x.1) (mo.toSyn K) with h | h | h
      · exact Or.inl h
      · exfalso
        have h1 : x.1 = K := mo.toSyn.injective h
        have h2 : x.2 = L := by rw [h1] at hx; exact add_left_cancel hx
        exact hne (Prod.ext h1 h2)
      · right
        by_contra h'
        push Not at h'
        have := add_lt_add_of_lt_of_le mo h h'
        rw [← map_add, ← map_add, hx] at this
        exact lt_irrefl _ this
    have h1 : ‖coeff (K, L).1 f * coeff (K, L).2 g‖ = 1 := by rw [norm_mul, hf2, hg2, one_mul]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hrest.ne'), h1]
    exact max_eq_left hrest.le
  · rw [coeff_mul]
    refine ContractingPolydiscCoeff.norm_sum_lt _ _ zero_lt_one fun x hx => small x ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_contra h'
    push Not at h'
    have := add_le_add h'.1 h'.2
    rw [← map_add, ← map_add, hx] at this
    exact absurd hI (not_lt.2 this)

lemma isLeadingUnitIndex_pow {A : MvPowerSeries σ Q} {K : σ →₀ ℕ} (hA : IsLeadingUnitIndex mo A K) :
    ∀ n : ℕ, IsLeadingUnitIndex mo (A ^ n) (n • K) := by
  intro n
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact isLeadingUnitIndex_one mo
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isLeadingUnitIndex_mul mo ih hA

lemma constantCoeff_subst_of_constantCoeff_eq_zero {τ : Type} {A : MvPowerSeries τ Q} (hA : constantCoeff A = 0) (g : PowerSeries Q) :
    constantCoeff (PowerSeries.subst A g) = PowerSeries.constantCoeff g := by
  rw [PowerSeries.constantCoeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hA),
    finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [map_pow, hA, zero_pow hd, smul_zero]

theorem norm_coeff_lt_one_of_norm_coeff_subst_lt_one [LinearOrder σ] [WellFoundedGT σ] {A : MvPowerSeries σ Q} (hAint : ∀ I, ‖coeff I A‖ ≤ 1)
    (hA0 : constantCoeff A = 0) {I0 : σ →₀ ℕ} (hI0 : ‖coeff I0 A‖ = 1) (g : PowerSeries Q)
    (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ 1)
    (hsub : ∀ I : σ →₀ ℕ, I ≠ 0 → ‖coeff I (PowerSeries.subst A g)‖ < 1) :
    ∀ n : ℕ, 0 < n → ‖PowerSeries.coeff n g‖ < 1 := by
  classical
  let mo : MonomialOrder σ := MonomialOrder.degLex
  have hne : {s : mo.syn | ‖coeff (mo.toSyn.symm s) A‖ = 1}.Nonempty := ⟨mo.toSyn I0, by simpa using hI0⟩
  set s0 := WellFounded.min (wellFounded_lt (α := mo.syn)) _ hne with hs0
  set K := mo.toSyn.symm s0 with hK
  have hKs : mo.toSyn K = s0 := by rw [hK, AddEquiv.apply_symm_apply]
  have hlead : IsLeadingUnitIndex mo A K := by
    refine ⟨hAint, WellFounded.min_mem (wellFounded_lt (α := mo.syn)) _ hne, fun I hI => ?_⟩
    refine lt_of_le_of_ne (hAint I) fun h => ?_
    have hmem : mo.toSyn I ∈ {s : mo.syn | ‖coeff (mo.toSyn.symm s) A‖ = 1} := by simpa using h
    exact WellFounded.not_lt_min (wellFounded_lt (α := mo.syn)) _ hmem (by rw [← hs0, ← hKs]; exact hI)
  have hK0 : K ≠ 0 := by
    intro h
    have := hlead.2.1
    rw [h, coeff_zero_eq_constantCoeff_apply, hA0, norm_zero] at this
    exact zero_ne_one this
  have hKpos : 0 < mo.toSyn K := by
    rw [← MonomialOrder.bot_eq_zero, bot_lt_iff_ne_bot, MonomialOrder.bot_eq_zero, ← map_zero mo.toSyn]
    exact fun h => hK0 (mo.toSyn.injective h)
  by_contra hcon
  push Not at hcon
  have hex : ∃ n, 0 < n ∧ ‖PowerSeries.coeff n g‖ = 1 := by
    obtain ⟨n, hn, h⟩ := hcon
    exact ⟨n, hn, le_antisymm (hg n) h⟩
  set n1 := Nat.find hex with hn1
  obtain ⟨hn1pos, hn1g⟩ := Nat.find_spec hex
  have hmin : ∀ d, 0 < d → d < n1 → ‖PowerSeries.coeff d g‖ < 1 := fun d hd hdn =>
    lt_of_le_of_ne (hg d) fun h => Nat.find_min hex hdn ⟨hd, h⟩
  set M := n1 • K with hM
  have hM0 : M ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ : ∃ x, K x ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hK0 (Finsupp.ext h')
    have := congrArg (fun F : σ →₀ ℕ => F x) h
    simp only [hM, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this
    rcases Nat.mul_eq_zero.1 this with h1 | h1 <;> omega
  have hS : Function.support (fun d : ℕ => PowerSeries.coeff d g • coeff M (A ^ d)) ⊆
      ↑(Finset.range (M.degree + n1 + 1)) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    exact hd (by rw [coeff_pow_eq_zero_of_degree_lt hA0 d M (by omega), smul_zero])
  have hcoef := PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hA0) g M
  rw [finsum_eq_sum_of_support_subset _ hS] at hcoef
  have hn1mem : n1 ∈ Finset.range (M.degree + n1 + 1) := Finset.mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ hn1mem] at hcoef
  have hrest : ‖∑ d ∈ (Finset.range (M.degree + n1 + 1)).erase n1,
      PowerSeries.coeff d g • coeff M (A ^ d)‖ < 1 := by
    refine ContractingPolydiscCoeff.norm_sum_lt _ _ zero_lt_one fun d hd => ?_
    have hdn : d ≠ n1 := (Finset.mem_erase.1 hd).1
    rw [smul_eq_mul, norm_mul]
    rcases Nat.lt_or_gt_of_ne hdn with h | h
    · rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, pow_zero, coeff_one, if_neg hM0, norm_zero, mul_zero]; exact zero_lt_one
      · exact mul_lt_one_of_nonneg_of_lt_one_of_le_one (norm_nonneg _) (hmin d h0 h) (norm_coeff_pow_le_one hAint d M)
    · have hlt : mo.toSyn M < mo.toSyn (d • K) := by
        have e : d • K = n1 • K + (d - n1) • K := by
          rw [← add_smul]; congr 1; omega
        have hpos : 0 < mo.toSyn ((d - n1) • K) := by
          rw [map_nsmul]
          exact nsmul_pos hKpos (by omega)
        rw [e, map_add, hM]
        simpa using add_lt_add_of_lt_of_le mo hpos (le_refl (mo.toSyn (n1 • K))) |>.trans_eq (add_comm _ _)
      calc ‖PowerSeries.coeff d g‖ * ‖coeff M (A ^ d)‖ ≤ 1 * ‖coeff M (A ^ d)‖ :=
            mul_le_mul_of_nonneg_right (hg d) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact (isLeadingUnitIndex_pow mo hlead d).2.2 M hlt
  have h1 : ‖PowerSeries.coeff n1 g • coeff M (A ^ n1)‖ = 1 := by
    rw [smul_eq_mul, norm_mul, hn1g, (isLeadingUnitIndex_pow mo hlead n1).2.1, one_mul]
  have htot : ‖coeff M (PowerSeries.subst A g)‖ = 1 := by
    rw [hcoef, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hrest.ne'), h1]
    exact max_eq_left hrest.le
  exact absurd (hsub M hM0) (by rw [htot]; exact lt_irrefl 1)

end

end LeadingUnitIndex

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.FiberSystems

theorem normCoeffFlowAtAnchorLtOne_of_existsGoodFiberSystem [CharP k p] (hLF : Desingularization.LogResolution.ArtinSchreierFlows.ExistsGoodFiberSystem k p) (hTaylorChart : Desingularization.LogResolution.ArtinSchreierFlows.ExistsTaylorChart k p)
    (hLS : Desingularization.LogResolution.ArtinSchreierFlows.ExistsLiftOfCentred k p) (hPB : Desingularization.LogResolution.ArtinSchreierFlows.ExistsNormalFormPBasis k p) : NormCoeffFlowAtAnchorLtOne k p := by
  classical
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y hs he hkap W _hB b m hm
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨y, Ψ, -, hFib, I0, hI0⟩ := hLF K P v G η n t s e' j hj hη hF hsj Y hs he hkap W
  obtain ⟨Z⟩ := hTaylorChart K P v G η n t s e' j hj hη hF hsj Y hs he hkap W
  obtain ⟨tt, htt, -, hspan⟩ := hPB K P v G η n t s e' j hj hη hF hsj Y hs he hkap
  have hQp : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  let Ψ₂ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z.E.Q := (Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.mapAlgHom Z.E.i).comp Ψ
  have hctr : IsContractingPolydisc (baseSubfield k t j) (Z.E.i.comp η) Ψ₂ := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · show constantCoeff (map (Z.E.i : P →+* Z.E.Q) (Ψ h)) = _
      rw [constantCoeff_map, hFib.ctr.const]; rfl
    · show ‖coeff I (map (Z.E.i : P →+* Z.E.Q) (Ψ h))‖ ≤ ‖Z.E.i (η h)‖
      rw [coeff_map]
      show ‖Z.E.i _‖ ≤ _
      rw [Z.E.iso, Z.E.iso]; exact hFib.ctr.contr h I
    · show map (Z.E.i : P →+* Z.E.Q) (Ψ b) = _
      rw [hFib.ctr.cst b hb, map_C]; rfl
  obtain ⟨l, hl⟩ := hLS K P v G η n t s e' j hj hη hF hsj Y hs he hkap W Z (n - j) Ψ₂ hctr
  have hl' : Z.IsLiftToFiber (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l := hl
  set R := Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.lineSubstTaylor Z Ψ l hl' with hR
  have hmemN : ∀ q : P, q ∈ Y.T.KK → Z.E.i q ∈ Z.N := by
    intro q hq
    have h0 : Z.E.i q ∈ Z.N₀ := by rw [Z.N₀_eq]; exact ⟨q, hq, rfl⟩
    let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C ⟨_, h0⟩, ⟨‖Z.E.i q‖, fun I => by
      erw [MvPowerSeries.coeff_C]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _⟩⟩
    have hζ : Z.Z.ζ f = Z.E.i q := by rw [Z.Z.cst ⟨_, h0⟩ f rfl]
    rw [← hζ]; exact Z.Z.mem f
  let iN : Y.T.K' →+* Z.N :=
    ((Z.E.i : P →+* Z.E.Q).comp Y.T.K'.subtype).codRestrict Z.N fun x => hmemN _ (Y.T.le₂ x.2)
  have hiN : ∀ x : Y.T.K', ((iN x : Z.N) : Z.E.Q) = Z.E.i (x : P) := fun x => rfl
  set A' := l (Sum.inr 0) with hA'
  have hA'0 : constantCoeff A' = 0 := (hl.1 (Sum.inr 0)).2
  have hA'int : ∀ I, ‖coeff I A'‖ ≤ 1 := (hl.1 (Sum.inr 0)).1
  have hPs : PowerSeries.HasSubst A' := PowerSeries.HasSubst.of_constantCoeff_zero hA'0
  have hlam0 : Z.E.i (W.lam : P) ≠ 0 := by
    intro h
    have : ‖Z.E.i (W.lam : P)‖ = 0 := by rw [h, norm_zero]
    rw [Z.E.iso, norm_eq_zero] at this
    exact W.lam_mem.2 (Subtype.ext this)
  have hAdef : A' = (Z.E.i (W.lam : P))⁻¹ •
      (map (Z.E.i : P →+* Z.E.Q) (Ψ (Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj)) - C (Z.E.i (η (Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj)))) := hl.2.2.2 0
  let φ : Y.T.K' →+* Z.E.Q := (Z.E.i : P →+* Z.E.Q).comp Y.T.K'.subtype
  let f2 : Y.T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z.E.Q :=
    (PowerSeries.substAlgHom (R := Z.E.Q) hPs).toRingHom.comp ((PowerSeries.map φ).comp W.ψ)
  have hf2 : ∀ x, f2 x = PowerSeries.subst A' (PowerSeries.map φ (W.ψ x)) := fun x => by
    show (PowerSeries.substAlgHom (R := Z.E.Q) hPs) _ = _
    rw [PowerSeries.coe_substAlgHom]; rfl
  have hMaxContactCover : R.comp iN = f2 := by
    refine Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField.ringHom_ext_of_constantCoeff_eq (p := p) tt (fun x => ?_) _ _ (fun x => ?_) (fun mm => ?_)
    · obtain ⟨c, hc⟩ := hspan x
      exact ⟨c, hc⟩
    · rw [RingHom.comp_apply, hR, Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.constantCoeff_lineSubstTaylor, hiN, hf2, LeadingUnitIndex.constantCoeff_subst_of_constantCoeff_eq_zero hA'0,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, W.const]; rfl
    · set h := t (Fin.castLE hj mm) with hh
      have h1 : R (iN (tt mm)) = map (Z.E.i : P →+* Z.E.Q) (Ψ h) :=
        Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.lineSubstTaylor_of_eq_embedding_comp Z Ψ l hl' _ h (by rw [hiN, htt mm])
      rw [RingHom.comp_apply, h1, hf2]
      by_cases hmj : (mm : ℕ) < j
      · have hmem : h ∈ baseSubfield k t j :=
          IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj mm, by simpa using hmj, rfl⟩
        rw [W.apply_eq_C_of_base (tt mm) h hmem (htt mm), hFib.ctr.cst h hmem, map_C, PowerSeries.map_C,
          PowerSeries.subst_C]
        show C (Z.E.i (η h)) = C (Z.E.i ((tt mm : Y.T.K') : P))
        rw [htt mm]
      · have hml : mm = Fin.last j := Fin.ext (by have := mm.2; simp; omega)
        have hsx : h = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj := by rw [hh, hml]; rfl
        have hmv := W.mv (tt mm) (by rw [htt mm]; exact congrArg η hsx)
        rw [hmv, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X,
          ← PowerSeries.coe_substAlgHom hPs, map_add, map_mul, PowerSeries.coe_substAlgHom hPs,
          PowerSeries.subst_C, PowerSeries.subst_C, PowerSeries.subst_X hPs,
          hAdef, smul_eq_C_mul, ← mul_assoc, ← map_mul]
        show map (Z.E.i : P →+* Z.E.Q) (Ψ h) = C (Z.E.i ((tt mm : Y.T.K') : P)) +
          C (Z.E.i (W.lam : P) * (Z.E.i (W.lam : P))⁻¹) *
            (map (Z.E.i : P →+* Z.E.Q) (Ψ (Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj)) - C (Z.E.i (η (Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj))))
        rw [mul_inv_cancel₀ hlam0, map_one, one_mul, htt mm, ← hsx]
        ring
  set c : K := (Y.T.an.ss b : K) with hc
  by_cases hc0 : c = 0
  · have : Y.T.an.ss b = 0 := Subtype.ext hc0
    rw [this, map_zero, map_zero, map_zero, norm_zero]
    exact zero_lt_one
  have hηc : ‖η c‖ = 1 := Y.T.an.triv c (Y.T.an.ss b).2 hc0
  set sg : Y.T.K' := Y.T.an.al (Y.T.an.ss b) with hsg
  have hB' : ∀ mm : Fin n, (mm : ℕ) < s → t mm ∈ baseSubfield k t j := fun mm hmm =>
    IntermediateField.subset_adjoin k _ ⟨mm, by show (mm : ℕ) < j; omega, rfl⟩
  have hCC : ∀ I : Fin (n - j) →₀ ℕ, I ≠ 0 → ‖coeff I (Ψ c)‖ < ‖η c‖ := by
    intro I hI
    obtain ⟨m0, hm0⟩ : ∃ m0, I m0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    set N := ∑ mm, I mm
    have hN : ¬ p ^ N ∣ I m0 := by
      intro hd
      have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
      have h2 : I m0 ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m0)
      have h3 := Nat.lt_pow_self (n := N) (Fact.out : p.Prime).one_lt
      omega
    exact ContractingPolydiscCoeff.norm_coeff_lt_of_isContractingPolydisc hη hF.gr hB' hFib.ctr N c hc0 I ⟨m0, hN⟩
  have hsmall : ∀ I : Fin (n - j) →₀ ℕ, I ≠ 0 → ‖coeff I (f2 sg)‖ < 1 := by
    intro I hI
    let x1 : Z.N := ⟨Z.E.i (η c), hmemN _ (Y.T.L_le c)⟩
    have e : iN sg = x1 - (x1 - iN sg) := by ring
    rw [← hMaxContactCover, RingHom.comp_apply, e, map_sub, map_sub]
    have h1 : R x1 = map (Z.E.i : P →+* Z.E.Q) (Ψ c) := Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.lineSubstTaylor_of_eq_embedding_comp Z Ψ l hl' x1 c rfl
    have h2 : ‖coeff I (R x1)‖ < 1 := by
      rw [h1, coeff_map]
      show ‖Z.E.i (coeff I (Ψ c))‖ < 1
      rw [Z.E.iso, ← hηc]; exact hCC I hI
    have h3 : ‖coeff I (R (x1 - iN sg))‖ < 1 := by
      refine lt_of_le_of_lt (Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution.norm_coeff_lineSubstTaylor_le Z Ψ l hl' _ I) ?_
      show ‖((x1 - iN sg : Z.N) : Z.E.Q)‖ < 1
      rw [Subfield.coe_sub, hiN]
      show ‖Z.E.i (η c) - Z.E.i (sg : P)‖ < 1
      rw [← map_sub, Z.E.iso]
      exact lt_of_le_of_lt (Y.T.an.al_ss b) Y.T.an.ρ_lt
    refine lt_of_le_of_lt ?_ (max_lt h2 h3)
    rw [sub_eq_add_neg, ← norm_neg (coeff I (R (x1 - iN sg)))]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hA'I0 : ‖coeff I0 A'‖ = 1 := by
    rw [← hI0, hAdef, Desingularization.LogResolution.ArtinSchreierFlows.normalizedDisplacement, coeff_smul, coeff_smul, map_sub, map_sub, coeff_map, coeff_C, coeff_C,
      hFib.ctr.const]
    split_ifs
    · rw [norm_mul, norm_mul, norm_inv, norm_inv, Z.E.iso]
      congr 1
      rw [← Z.E.iso (coeff I0 (Ψ (Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj)) - η (Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj)), map_sub]
      rfl
    · rw [norm_mul, norm_mul, norm_inv, norm_inv, Z.E.iso, sub_zero, sub_zero]
      congr 1
      exact Z.E.iso _
  have hg : ∀ nn, ‖PowerSeries.coeff nn (PowerSeries.map φ (W.ψ sg))‖ ≤ 1 := fun nn => by
    rw [PowerSeries.coeff_map]
    show ‖Z.E.i _‖ ≤ 1
    rw [Z.E.iso]
    exact (W.le sg nn).trans (Y.T.an.al_le _)
  have hlm := LeadingUnitIndex.norm_coeff_lt_one_of_norm_coeff_subst_lt_one hA'int hA'0 hA'I0 (PowerSeries.map φ (W.ψ sg)) hg
    (fun I hI => by rw [← hf2]; exact hsmall I hI) m hm
  rw [PowerSeries.coeff_map] at hlm
  have : ‖φ (PowerSeries.coeff m (W.ψ sg))‖ = ‖PowerSeries.coeff m (W.ψ sg)‖ := Z.E.iso _
  rw [this] at hlm
  exact hlm

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
