import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthoPBasisSeparableExtension
open scoped NNReal Topology IntermediateField

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PBasisConstructions.PPowerSpan
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange

section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] [CharP F p] {j : ℕ} (t : Fin j → F)

variable (p) in
def pPowerSpan (S : Subfield F) : Set F :=
  {x | ∃ a : (Fin j → Fin p) → F, (∀ I, a I ∈ S) ∧ x = ∑ I, monomial p t I * a I ^ p}

variable {t}

theorem zero_mem_pPowerSpan (S : Subfield F) : (0 : F) ∈ pPowerSpan p t S :=
  ⟨fun _ => 0, fun _ => S.zero_mem, by simp [zero_pow hp.out.ne_zero]⟩

theorem add_mem_pPowerSpan {S : Subfield F} {x y : F} (hx : x ∈ pPowerSpan p t S) (hy : y ∈ pPowerSpan p t S) : x + y ∈ pPowerSpan p t S := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨fun I => a I + b I, fun I => S.add_mem (ha I) (hb I), ?_⟩
  simp only [add_pow_char, mul_add, Finset.sum_add_distrib]

theorem sub_mem_pPowerSpan {S : Subfield F} {x y : F} (hx : x ∈ pPowerSpan p t S) (hy : y ∈ pPowerSpan p t S) : x - y ∈ pPowerSpan p t S := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨fun I => a I - b I, fun I => S.sub_mem (ha I) (hb I), ?_⟩
  simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]

theorem pow_mul_mem_pPowerSpan {S : Subfield F} {x c : F} (hx : x ∈ pPowerSpan p t S) (hc : c ∈ S) : c ^ p * x ∈ pPowerSpan p t S := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun I => c * a I, fun I => S.mul_mem hc (ha I), ?_⟩
  simp only [Finset.mul_sum, mul_pow]
  exact Finset.sum_congr rfl fun I _ => by ring

theorem sum_mem_pPowerSpan {S : Subfield F} {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, f i ∈ pPowerSpan p t S) :
    ∑ i ∈ s, f i ∈ pPowerSpan p t S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_pPowerSpan (t := t) S
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_pPowerSpan (h i (Finset.mem_insert_self _ _)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem monomial_mul_pow_mem_pPowerSpan {S : Subfield F} (I : Fin j → Fin p) {c : F} (hc : c ∈ S) : monomial p t I * c ^ p ∈ pPowerSpan p t S := by
  classical
  refine ⟨fun K => if K = I then c else 0, fun K => ?_, ?_⟩
  · by_cases h : K = I
    · simp [h, hc]
    · simp [h]
  · simp [ite_pow, zero_pow hp.out.ne_zero]

theorem exists_monomial_mul_eq {S : Subfield F} (ht : ∀ i, t i ∈ S) (I I' : Fin j → Fin p) : ∃ c ∈ S, ∃ K : Fin j → Fin p,
    monomial p t I * monomial p t I' = monomial p t K * c ^ p := by
  refine ⟨∏ i, t i ^ (((I i : ℕ) + I' i) / p), prod_mem fun i _ => pow_mem (ht i) _,
    fun i => ⟨((I i : ℕ) + I' i) % p, Nat.mod_lt _ hp.out.pos⟩, ?_⟩
  unfold monomial
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod ((I i : ℕ) + I' i) p
  simp only
  rw [mul_comm] at this
  omega

theorem mul_mem_pPowerSpan {S : Subfield F} (ht : ∀ i, t i ∈ S) {x y : F} (hx : x ∈ pPowerSpan p t S) (hy : y ∈ pPowerSpan p t S) :
    x * y ∈ pPowerSpan p t S := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine sum_mem_pPowerSpan _ _ fun I _ => sum_mem_pPowerSpan _ _ fun I' _ => ?_
  obtain ⟨c, hc, K, hK⟩ := exists_monomial_mul_eq (S := S) ht I I'
  have : monomial p t I * a I ^ p * (monomial p t I' * b I' ^ p) = monomial p t K * (c * a I * b I') ^ p := by
    rw [mul_pow, mul_pow]; linear_combination (a I ^ p * b I' ^ p) * hK
  rw [this]
  exact monomial_mul_pow_mem_pPowerSpan K (S.mul_mem (S.mul_mem hc (ha I)) (hb I'))

theorem mem_of_mem_pPowerSpan {S : Subfield F} (ht : ∀ i, t i ∈ S) {x : F} (hx : x ∈ pPowerSpan p t S) : x ∈ S := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact sum_mem fun I _ => S.mul_mem (prod_mem fun i _ => pow_mem (ht i) _) (pow_mem (ha I) _)

theorem monomial_zero : monomial p t 0 = 1 := by simp [monomial]

theorem pow_mem_pPowerSpan {S : Subfield F} {c : F} (hc : c ∈ S) : c ^ p ∈ pPowerSpan p t S := by
  simpa [monomial_zero] using monomial_mul_pow_mem_pPowerSpan (t := t) 0 hc

theorem one_mem_pPowerSpan (S : Subfield F) : (1 : F) ∈ pPowerSpan p t S := by
  simpa using pow_mem_pPowerSpan (t := t) S.one_mem

variable (p) in
def pPowerSpanSubfield (S : Subfield F) (ht : ∀ i, t i ∈ S) : Subfield F where
  carrier := pPowerSpan p t S
  mul_mem' := mul_mem_pPowerSpan ht
  one_mem' := one_mem_pPowerSpan S
  add_mem' := add_mem_pPowerSpan
  zero_mem' := zero_mem_pPowerSpan S
  neg_mem' := fun {x} hx => by simpa using sub_mem_pPowerSpan (zero_mem_pPowerSpan S) hx
  inv_mem' := fun x hx => by
    by_cases h0 : x = 0
    · simpa [h0] using zero_mem_pPowerSpan (t := t) S
    have hxS : x ∈ S := mem_of_mem_pPowerSpan ht hx
    have hpow : ∀ n : ℕ, x ^ n ∈ pPowerSpan p t S := fun n => by
      induction n with
      | zero => simpa using one_mem_pPowerSpan (t := t) S
      | succ n ih => rw [pow_succ]; exact mul_mem_pPowerSpan ht ih hx
    have e : x⁻¹ ^ p * x ^ (p - 1) = x⁻¹ := by
      obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_lt.le).symm⟩
      rw [hm, pow_succ, Nat.add_sub_cancel, mul_comm (x⁻¹ ^ m) x⁻¹, mul_assoc, ← mul_pow,
        inv_mul_cancel₀ h0, one_pow, mul_one]
    rw [← e]
    exact pow_mul_mem_pPowerSpan (hpow _) (S.inv_mem hxS)

theorem mem_pPowerSpan_of_le_closure {S : Subfield F} (ht : ∀ i, t i ∈ S) {X : Set F} (hX : X ⊆ pPowerSpan p t S)
    (hS : S ≤ Subfield.closure X) : ∀ x ∈ S, x ∈ pPowerSpan p t S := fun x hx =>
  (Subfield.closure_le (t := pPowerSpanSubfield p S ht)).2 hX (hS hx)

end

section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type u} [NormedField F] [CharP F p] {j : ℕ} {t : Fin j → F}

theorem monomial_ne_zero (hne : ∀ i, t i ≠ 0) (J : Fin j → Fin p) : monomial p t J ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i)

variable (p t) in
def IsMonomialOrthogonal : Prop := ∀ (c : (Fin j → Fin p) → F) (J : Fin j → Fin p),
  ‖monomial p t J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p t I * c I ^ p‖

theorem sum_monomial_mul_sub_pow (a b : (Fin j → Fin p) → F) :
    ∑ I, monomial p t I * (a I - b I) ^ p = ∑ I, monomial p t I * a I ^ p - ∑ I, monomial p t I * b I ^ p := by
  simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]

theorem eq_of_sum_monomial_mul_pow_eq (hne : ∀ i, t i ≠ 0) (hO : IsMonomialOrthogonal p t) {a b : (Fin j → Fin p) → F}
    (h : ∑ I, monomial p t I * a I ^ p = ∑ I, monomial p t I * b I ^ p) : a = b := by
  funext J
  have key := hO (fun I => a I - b I) J
  rw [sum_monomial_mul_sub_pow, h, sub_self, norm_zero] at key
  have hm : 0 < ‖monomial p t J‖ := norm_pos_iff.2 (monomial_ne_zero hne J)
  have h1 : ‖a J - b J‖ ^ p ≤ 0 := by
    by_contra hc
    push Not at hc
    exact absurd key (not_le.2 (mul_pos hm hc))
  have h2 : ‖a J - b J‖ ^ p = 0 := le_antisymm h1 (by positivity)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff hp.out.ne_zero |>.1 h2))

theorem exists_eq_sum_monomial_of_mem_closure [CompleteSpace F] (S : Subfield F) (hne : ∀ i, t i ≠ 0) (hO : IsMonomialOrthogonal p t)
    (hS : ∀ x ∈ S, x ∈ pPowerSpan p t S) {x : F} (hx : x ∈ closure (S : Set F)) :
    ∃ a : (Fin j → Fin p) → F, (∀ I, a I ∈ closure (S : Set F)) ∧ x = ∑ I, monomial p t I * a I ^ p := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  choose a ha hrep using fun n => hS (u n) (hu n)
  have hc : ∀ J, CauchySeq (fun n => a n J) := by
    intro J
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hm : 0 < ‖monomial p t J‖ := norm_pos_iff.2 (monomial_ne_zero hne J)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (‖monomial p t J‖ * ε ^ p) (mul_pos hm (pow_pos hε p))
    refine ⟨N, fun m hm' n hn => ?_⟩
    have key := hO (fun I => a m I - a n I) J
    rw [sum_monomial_mul_sub_pow, ← hrep m, ← hrep n] at key
    have h2 : ‖monomial p t J‖ * ‖a m J - a n J‖ ^ p < ‖monomial p t J‖ * ε ^ p :=
      lt_of_le_of_lt key (by rw [← dist_eq_norm]; exact hN m hm' n hn)
    have h3 := lt_of_mul_lt_mul_left h2 hm.le
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ p hε.le h3
  choose b hb using fun J => cauchySeq_tendsto_of_complete (hc J)
  refine ⟨b, fun J => mem_closure_of_tendsto (hb J) (Filter.Eventually.of_forall fun n => ha n J), ?_⟩
  have hT : Filter.Tendsto (fun n => ∑ I, monomial p t I * a n I ^ p) Filter.atTop
      (𝓝 (∑ I, monomial p t I * b I ^ p)) :=
    tendsto_finsetSum _ fun I _ => ((hb I).pow p).const_mul _
  have hfu : (fun n => ∑ I, monomial p t I * a n I ^ p) = u := funext fun n => (hrep n).symm
  rw [hfu] at hT
  exact tendsto_nhds_unique hlim hT

end

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem monomial_single {K : Type u} [Field K] {n : ℕ} (t : Fin n → K) (i : Fin n) :
    monomial p t (Pi.single i ⟨1, hp.out.one_lt⟩) = t i := by
  unfold monomial
  rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem ne_zero_of_isPBasis {K : Type u} [Field K] {n : ℕ} {t : Fin n → K} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (i : Fin n) :
    t i ≠ 0 := by
  classical
  intro h0
  obtain ⟨a, -, hu⟩ := h 0
  have e1 := hu (fun _ => 0) (by simp [zero_pow hp.out.ne_zero])
  let s : Fin n → Fin p := Pi.single i ⟨1, hp.out.one_lt⟩
  have e2 := hu (fun I => if I = s then 1 else 0) (by
    beta_reduce
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb, zero_pow hp.out.ne_zero]) (by simp)]
    have := monomial_single (p := p) t i
    simp only [monomial] at this
    rw [if_pos rfl, one_pow, mul_one]
    exact (this.trans h0).symm)
  have := congrFun (e2.trans e1.symm) s
  simp at this
end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PBasisConstructions.PPowerSpan

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PBasisConstructions.PPowerSpan

private theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

variable (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]

theorem separableExtensionHasOrthoPBasis_of_isOrthoPBasis [CharP k p] (hO : IsOrthoPBasisBaseGenerators k p) : SeparableExtensionHasOrthoPBasisOfGroundMem k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y he hjs B K₂ θ tK htK hB hcl hsep hK₂ hkap htK2
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CompleteSpace Y.T.K' := completeSpace_of_sphericallyComplete Y.T.sph
  have hT := hO K P v G η n t s e' j hj hη hF hsj Y he hjs tK htK
  have hOr : IsMonomialOrthogonal p tK := hT.2
  have hne : ∀ i, tK i ≠ 0 := fun i h => by
    have h1 : (tK i : P) = 0 := by rw [h]; rfl
    rw [htK] at h1
    exact ne_zero_of_isPBasis hF.pb _ ((map_eq_zero η).1 h1)
  obtain ⟨e0, d0, r, he0, hs, -, hGs, -⟩ := hF.lay
  subst he
  have hGe : G.e ≤ j := by omega
  have hGs' : ∀ i : Fin G.e, (G.s i : K) = t (Fin.castLE hj (Fin.castLE hGe i)) := fun i => by
    rw [hGs i, if_pos (by omega), extendByZero, dif_pos (by omega)]
    rfl
  set S : Set Y.T.K' := {y : Y.T.K' | ∃ x ∈ G.kap, (y : P) = η x} ∪
    {y : Y.T.K' | ∃ i : Fin j, G.e ≤ (i : ℕ) ∧ (i : ℕ) < s ∧ (y : P) = η (t (Fin.castLE hj i))} with hSdef
  set S0 : Subfield Y.T.K' := Subfield.closure S with hS0def
  have htS0 : ∀ i, tK i ∈ S0 := fun i => by
    by_cases hi : G.e ≤ (i : ℕ)
    · exact Subfield.subset_closure (Or.inr ⟨i, hi, hjs ▸ i.2, htK i⟩)
    · refine Subfield.subset_closure (Or.inl ⟨G.s ⟨i, by omega⟩, (G.s _).2, ?_⟩)
      rw [htK i, hGs']
      rfl
  have htP : ∀ {S' : Subfield Y.T.K'} (i : Fin j), tK i ∈ S' → tK i ∈ pPowerSpan p tK S' := fun {S'} i _ => by
    simpa [monomial_single] using monomial_mul_pow_mem_pPowerSpan (t := tK) (S := S') (Pi.single i ⟨1, hp.out.one_lt⟩) S'.one_mem
  have hgens : S ⊆ pPowerSpan p tK S0 := by
    rintro y (⟨x, hx, hy⟩ | ⟨i, -, -, hy⟩)
    · obtain ⟨a, ha, -⟩ := G.pb ⟨x, hx⟩
      choose b hbK hbη using fun I => hkap (a I) (a I).2
      have hbS : ∀ I, b I ∈ S0 := fun I => Subfield.subset_closure (Or.inl ⟨a I, (a I).2, hbη I⟩)
      have hy' : y = ∑ I, (∏ i, tK (Fin.castLE hGe i) ^ (I i : ℕ)) * b I ^ p := by
        apply Subtype.ext
        rw [hy, show x = ((⟨x, hx⟩ : G.kap) : K) from rfl, ha]
        simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_sum,
          map_mul, map_pow, SubmonoidClass.coe_finsetProd, map_prod, hbη, htK, hGs']
      rw [hy']
      exact (pPowerSpanSubfield p S0 htS0).sum_mem fun I _ => (pPowerSpanSubfield p S0 htS0).mul_mem
        ((pPowerSpanSubfield p S0 htS0).prod_mem fun i _ => (pPowerSpanSubfield p S0 htS0).pow_mem (htP _ (htS0 _)) _)
        (pow_mem_pPowerSpan (hbS I))
    · have : y = tK i := Subtype.ext (hy.trans (htK i).symm)
      rw [this]
      exact htP i (htS0 i)
  have hS0 : ∀ x ∈ S0, x ∈ pPowerSpan p tK S0 := mem_pPowerSpan_of_le_closure htS0 hgens le_rfl
  have hBsp : ∀ x ∈ B, ∃ a : (Fin j → Fin p) → Y.T.K', (∀ I, a I ∈ B) ∧ x = ∑ I, monomial p tK I * a I ^ p := by
    intro x hx
    have hx' : x ∈ closure (S0 : Set Y.T.K') := by rw [← hB]; exact hx
    obtain ⟨a, ha, e⟩ := exists_eq_sum_monomial_of_mem_closure S0 hne hOr hS0 hx'
    exact ⟨a, fun I => by rw [← SetLike.mem_coe, hB]; exact ha I, e⟩
  have hBK : B ≤ K₂ := hK₂ ▸ le_sup_left
  have hθ : θ ∈ K₂ := hK₂ ▸ (le_sup_right : Subfield.closure {θ} ≤ B ⊔ Subfield.closure {θ})
    (Subfield.subset_closure rfl)
  have : ExpChar B p := ExpChar.prime hp.out
  have hrange : Set.range (algebraMap B Y.T.K') = (B : Set Y.T.K') := by
    ext x
    exact ⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  have eK : K₂ = Subfield.closure ((B : Set Y.T.K') ∪ {θ ^ p}) := by
    have e2 := congrArg IntermediateField.toSubfield
      (IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable B Y.T.K' hsep p)
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield, hrange] at e2
    rw [← e2, hK₂, Subfield.closure_union, Subfield.closure_eq]
  have hX : (B : Set Y.T.K') ∪ {θ ^ p} ⊆ pPowerSpan p tK K₂ := by
    rintro x (hx | hx)
    · obtain ⟨a, ha, e⟩ := hBsp x hx
      exact ⟨a, fun I => hBK (ha I), e⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact pow_mem_pPowerSpan hθ
  have hK2sp : ∀ x ∈ K₂, x ∈ pPowerSpan p tK K₂ := mem_pPowerSpan_of_le_closure htK2 hX eK.le
  refine ⟨fun a => ⟨tK a, htK2 a⟩, fun a => htK a, ?_, ?_⟩
  · intro f
    obtain ⟨a, ha, hf⟩ := hK2sp f f.2
    refine ⟨fun I => ⟨a I, ha I⟩, ?_, ?_⟩
    · apply Subtype.ext
      simpa [monomial] using hf
    · intro b hb
      have hb' : (f : Y.T.K') = ∑ I, monomial p tK I * (b I : Y.T.K') ^ p := by
        simpa [monomial] using congrArg Subtype.val hb
      have := eq_of_sum_monomial_mul_pow_eq hne hOr (hb'.symm.trans hf)
      funext I
      exact Subtype.ext (congrFun this I)
  · intro c J
    have := hOr (fun I => (c I : Y.T.K')) J
    simpa [monomial] using this

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
