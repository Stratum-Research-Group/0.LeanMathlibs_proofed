import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.UnitTransitionMatrix
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable {p : ℕ} [hp : Fact p.Prime] {κ F : Type u} [Field κ] [CharP κ p] [Field F] [CharP F p] [Algebra κ F]
  {ι : Type} [Fintype ι] [DecidableEq ι] {v : Valuation F ℝ≥0} {S : Subalgebra κ F} {r : ℕ} {x : Fin r → F}

section
omit hp [CharP κ p] [CharP F p]

theorem ne_zero_of_valuation_eq_one {h : F} (h1 : v h = 1) : h ≠ 0 := fun h0 => by simp [h0] at h1

theorem isUnitTimesMonomial_of_valuation_eq_one {e : F} (he : e ∈ S) (h1 : v e = 1) : IsUnitTimesMonomial v S x e := ⟨e, he, h1, 0, by simp⟩

theorem isUnitTimesMonomial_one : IsUnitTimesMonomial v S x 1 := isUnitTimesMonomial_of_valuation_eq_one S.one_mem (map_one v)

theorem isUnitTimesMonomial_mul (hx : ∀ i, x i ≠ 0) {a b : F} (ha : IsUnitTimesMonomial v S x a) (hb : IsUnitTimesMonomial v S x b) : IsUnitTimesMonomial v S x (a * b) := by
  obtain ⟨e, he, h1, α, rfl⟩ := ha
  obtain ⟨e', he', h1', β, rfl⟩ := hb
  refine ⟨e * e', S.mul_mem he he', by rw [map_mul, h1, h1', one_mul], α + β, ?_⟩
  simp only [Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]; ring

theorem ne_zero_of_isUnitTimesMonomial (hx : ∀ i, x i ≠ 0) {a : F} (ha : IsUnitTimesMonomial v S x a) : a ≠ 0 := by
  obtain ⟨e, -, h1, α, rfl⟩ := ha
  exact mul_ne_zero (ne_zero_of_valuation_eq_one h1) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i))

theorem isUnitTimesMonomial_prod (hx : ∀ i, x i ≠ 0) {J : Type*} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, IsUnitTimesMonomial v S x (f j)) :
    IsUnitTimesMonomial v S x (∏ j ∈ s, f j) :=
  Finset.prod_induction _ (IsUnitTimesMonomial v S x) (fun _ _ => isUnitTimesMonomial_mul hx) isUnitTimesMonomial_one h

theorem isUnitTimesMonomial_pow (hx : ∀ i, x i ≠ 0) {a : F} (ha : IsUnitTimesMonomial v S x a) (n : ℕ) : IsUnitTimesMonomial v S x (a ^ n) := by
  induction n with
  | zero => simpa using isUnitTimesMonomial_one
  | succ k ih => rw [pow_succ]; exact isUnitTimesMonomial_mul hx ih ha

theorem isUnitTimesMonomial_of_mul (hv : ∀ f ∈ S, v f ≤ 1) (hxS : ∀ i, x i ∈ S) (hx : ∀ i, x i ≠ 0)
    (hpr : ∀ i, ∀ a ∈ S, ∀ b ∈ S, (∃ y ∈ S, a * b = x i * y) → (∃ y ∈ S, a = x i * y) ∨ ∃ y ∈ S, b = x i * y)
    {d c : F} (hd : d ∈ S) (hc : c ∈ S) (hm : IsUnitTimesMonomial v S x (d * c)) : IsUnitTimesMonomial v S x d := by
  have key : ∀ (l : List (Fin r)) (e d c : F), e ∈ S → v e = 1 → d ∈ S → c ∈ S → d * c = e * (l.map x).prod →
      IsUnitTimesMonomial v S x d := by
    intro l
    induction l with
    | nil =>
      intro e d c _ h1 hd hc h
      simp only [List.map_nil, List.prod_nil, mul_one] at h
      refine isUnitTimesMonomial_of_valuation_eq_one hd (le_antisymm (hv d hd) ?_)
      calc (1 : ℝ≥0) = v d * v c := by rw [← map_mul, h, h1]
        _ ≤ v d * 1 := by gcongr; exact hv c hc
        _ = v d := mul_one _
    | cons i l ih =>
      intro e d c he h1 hd hc h
      simp only [List.map_cons, List.prod_cons] at h
      have hl : (l.map x).prod ∈ S := S.list_prod_mem fun y hy => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact hxS j
      rcases hpr i d hd c hc ⟨e * (l.map x).prod, S.mul_mem he hl, by rw [h]; ring⟩ with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · have := ih e y c he h1 hy hc (mul_left_cancel₀ (hx i) (by linear_combination h))
        refine isUnitTimesMonomial_mul hx ⟨1, S.one_mem, map_one v, Pi.single i 1, ?_⟩ this
        rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
      · exact ih e d y he h1 hd hy (mul_left_cancel₀ (hx i) (by linear_combination h))
  have hlist : ∀ n : Fin r → ℕ, ∃ l : List (Fin r), (l.map x).prod = ∏ i, x i ^ n i := fun n =>
    Finset.prod_induction _ (fun y => ∃ l : List (Fin r), (l.map x).prod = y)
      (by rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩; exact ⟨l ++ l', by simp⟩) ⟨[], by simp⟩
      fun i _ => ⟨List.replicate (n i) i, by simp⟩
  obtain ⟨e, he, h1, α, hα⟩ := hm
  obtain ⟨l, hl⟩ := hlist fun i => (α i).toNat
  refine key l e d (c * ∏ i, x i ^ (-α i).toNat) he h1 hd
    (S.mul_mem hc (Subalgebra.prod_mem _ fun i _ => S.pow_mem (hxS i) _)) ?_
  rw [← mul_assoc, hα, hl, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx _)]
  congr 1
  omega

def monomialDenominators (v : Valuation F ℝ≥0) (S A : Subalgebra κ F) (x : Fin r → F) (hx : ∀ i, x i ≠ 0) : Subalgebra κ F where
  carrier := {f | ∃ b ∈ A, IsUnitTimesMonomial v S x b ∧ f * b ∈ A}
  mul_mem' := by
    rintro f g ⟨b, hb, mb, hf⟩ ⟨c, hc, mc, hg⟩
    exact ⟨b * c, A.mul_mem hb hc, isUnitTimesMonomial_mul hx mb mc, by
      rw [show f * g * (b * c) = f * b * (g * c) by ring]; exact A.mul_mem hf hg⟩
  add_mem' := by
    rintro f g ⟨b, hb, mb, hf⟩ ⟨c, hc, mc, hg⟩
    exact ⟨b * c, A.mul_mem hb hc, isUnitTimesMonomial_mul hx mb mc, by
      rw [show (f + g) * (b * c) = f * b * c + g * c * b by ring]
      exact A.add_mem (A.mul_mem hf hc) (A.mul_mem hg hb)⟩
  algebraMap_mem' c := ⟨1, A.one_mem, isUnitTimesMonomial_one, by rw [mul_one]; exact A.algebraMap_mem c⟩

theorem le_monomialDenominators {A : Subalgebra κ F} {hx : ∀ i, x i ≠ 0} : A ≤ monomialDenominators v S A x hx := fun f hf =>
  ⟨1, A.one_mem, isUnitTimesMonomial_one, by rwa [mul_one]⟩

theorem inv_mem_monomialDenominators {A : Subalgebra κ F} {hx : ∀ i, x i ≠ 0} {e : F} (he : e ∈ monomialDenominators v S A x hx) (hm : IsUnitTimesMonomial v S x e) :
    e⁻¹ ∈ monomialDenominators v S A x hx := by
  obtain ⟨b, hb, mb, h⟩ := he
  exact ⟨e * b, h, isUnitTimesMonomial_mul hx hm mb, by rwa [← mul_assoc, inv_mul_cancel₀ (ne_zero_of_isUnitTimesMonomial hx hm), one_mul]⟩

theorem exists_common_monomialDenominator {A : Subalgebra κ F} {hx : ∀ i, x i ≠ 0} {J : Type*} [Fintype J] (c : J → F)
    (hc : ∀ j, c j ∈ monomialDenominators v S A x hx) : ∃ b ∈ A, IsUnitTimesMonomial v S x b ∧ ∀ j, c j * b ∈ A := by
  classical
  choose d hdA hdm hdx using hc
  refine ⟨∏ j, d j, Subalgebra.prod_mem _ fun z _ => hdA _, isUnitTimesMonomial_prod hx _ _ fun z _ => hdm _, fun j => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j), ← mul_assoc]
  exact A.mul_mem (hdx _) (Subalgebra.prod_mem _ fun z _ => hdA _)
end

theorem exists_fin_hasPBasisComponentsIn_of_fg (hκ : IsFrobeniusFinite p κ) (A : Subalgebra κ F) (hA : A.FG) :
    ∃ (n : ℕ) (g : Fin n → F), (∀ i, g i ∈ A) ∧ ∀ a ∈ A, HasPBasisComponentsIn p g A a := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_eq_sum_pow_mul_of_isFrobeniusFinite hκ
  obtain ⟨g0, hg0⟩ := hA
  let G : Finset F := g0 ∪ s.image (algebraMap κ F)
  let g : Fin G.card → F := fun i => (G.equivFin.symm i : F)
  have hgA : ∀ i, g i ∈ A := fun i => by
    rcases Finset.mem_union.1 (G.equivFin.symm i).2 with h | h
    · exact hg0 ▸ Algebra.subset_adjoin h
    · obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h
      show (G.equivFin.symm i : F) ∈ A
      rw [← hu]; exact A.algebraMap_mem u
  have hvar : ∀ x ∈ G, HasPBasisComponentsIn p g A x := fun x hx => by
    have := hasPBasisComponentsIn_prod_pow (p := p) g A hgA (Pi.single (G.equivFin ⟨x, hx⟩) 1)
    rw [Finset.prod_eq_single (G.equivFin ⟨x, hx⟩) (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
      Pi.single_eq_same, pow_one] at this
    simpa [g] using this
  refine ⟨_, g, hgA, fun x hx => ?_⟩
  rw [← hg0] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hvar x (Finset.mem_union_left _ hx)
  | algebraMap c =>
    obtain ⟨f, hf⟩ := hs c
    rw [hf, map_sum]
    refine hasPBasisComponentsIn_sum g A _ _ fun u hu => ?_
    rw [map_mul, map_pow, mul_comm]
    exact hasPBasisComponentsIn_mul_pow g A (hvar _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) (A.algebraMap_mem _)
  | add x y _ _ hx hy => exact hasPBasisComponentsIn_add g A hx hy
  | mul x y _ _ hx hy => exact hasPBasisComponentsIn_mul g A hgA hx hy

theorem exists_isUnitTimesMonomial_conductor (hκ : IsFrobeniusFinite p κ) (t : ι → F) (A : Subalgebra κ F) (hA : A.FG) (hx : ∀ i, x i ≠ 0)
    (hsp : ∀ a ∈ A, HasPBasisComponentsIn p t (monomialDenominators v S A x hx) a) :
    ∃ j ∈ A, IsUnitTimesMonomial v S x j ∧ ∀ a ∈ A, HasPBasisComponentsIn p t A (j ^ p * a) := by
  classical
  obtain ⟨n, g, hgA, hall⟩ := exists_fin_hasPBasisComponentsIn_of_fg (p := p) hκ A hA
  have hm : ∀ J, pMonomial p g J ∈ A := fun J => Subalgebra.prod_mem _ fun i _ => A.pow_mem (hgA i) _
  choose c hcd hc using fun J => hsp _ (hm J)
  obtain ⟨j, hjA, hjm, hj⟩ := exists_common_monomialDenominator (hx := hx) (fun z : (Fin n → Fin p) × (ι → Fin p) => c z.1 z.2) fun z => hcd _ _
  refine ⟨j, hjA, hjm, fun a ha => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hall a ha
  rw [Finset.mul_sum]
  refine hasPBasisComponentsIn_sum t A _ _ fun J _ => ?_
  rw [← mul_assoc]
  refine hasPBasisComponentsIn_mul_pow t A ⟨fun I => c J I * j, fun I => hj (J, I), ?_⟩ (hy J)
  rw [hc J, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by ring

theorem isPIndependent_and_pSpansWithin_of_sub_mem_pow (hv : ∀ f ∈ S, v f ≤ 1) (hinv : ∀ f ∈ S, v f = 1 → f⁻¹ ∈ S) {t' t : ι → F} (hI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t')
    (ht' : ∀ i, t' i ∈ S) (hS : PSpansWithin p (S : Set F) t') {μ : F} (hμS : μ ∈ S) (hμ : v μ < 1)
    (ht : ∀ i, ∃ z ∈ S, t i = t' i + μ ^ p * z) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t ∧ PSpansWithin p (S : Set F) t := by
  classical
  let P : F → F → Prop := fun a b => b ∈ S ∧ ∃ z ∈ S, a = b + μ ^ p * z
  have hP1 : P 1 1 := ⟨S.one_mem, 0, S.zero_mem, by simp⟩
  have hPm : ∀ a b a' b', P a b → P a' b' → P (a * a') (b * b') := by
    rintro _ b _ b' ⟨hb, z, hz, rfl⟩ ⟨hb', z', hz', rfl⟩
    exact ⟨S.mul_mem hb hb', z * b' + b * z' + μ ^ p * z * z', S.add_mem (S.add_mem (S.mul_mem hz hb') (S.mul_mem hb hz'))
      (S.mul_mem (S.mul_mem (S.pow_mem hμS _) hz) hz'), by ring⟩
  have hPp : ∀ i n, P (t i ^ n) (t' i ^ n) := fun i n => by
    induction n with
    | zero => simpa using hP1
    | succ k ih => rw [pow_succ, pow_succ]; exact hPm _ _ _ _ ih ⟨ht' i, ht i⟩
  have hJ : ∀ J, P (pMonomial p t J) (pMonomial p t' J) := fun J => by
    unfold pMonomial
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa using hP1
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi]; exact hPm _ _ _ _ (hPp _ _) ih
  choose z hz hzJ using fun J => (hJ J).2
  choose c hcS hc using fun J => hS _ (hz J)
  let M : Matrix (ι → Fin p) (ι → Fin p) S := Matrix.of fun J I => ⟨μ * c J I, S.mul_mem hμS (hcS J I)⟩
  let φ : S →+* F := S.val.toRingHom
  let E := φ.mapMatrix (1 + M)
  have hE : ∀ J, pMonomial p t J = ∑ I, pMonomial p t' I * E J I ^ p := fun J => by
    have : ∀ I, E J I = (if J = I then 1 else 0) + μ * c J I := fun I => by
      simp only [E, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, map_add, M, Matrix.of_apply]
      split_ifs <;> simp [φ]
    simp only [this, add_pow_char, mul_add, Finset.sum_add_distrib]
    rw [hzJ J, hc J, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single J (fun I _ hI => by simp [Ne.symm hI, hp.out.ne_zero]) (by simp)]; simp
    · exact Finset.sum_congr rfl fun I _ => by ring
  have hdet : IsUnit (1 + M).det := by
    let I : Ideal S := Ideal.span {⟨μ, hμS⟩}
    have h1 : Ideal.Quotient.mk I (1 + M).det = 1 := by
      rw [RingHom.map_det, map_add, map_one]
      have : (Ideal.Quotient.mk I).mapMatrix M = 0 := by
        ext J I'
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨⟨c J I', hcS J I'⟩, rfl⟩)
      rw [this, add_zero, Matrix.det_one]
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 ((Ideal.Quotient.eq (I := I)).1 (h1.trans (map_one _).symm))
    have hy' : (((1 + M).det : S) : F) = 1 + μ * y := by
      have := congrArg Subtype.val hy
      push_cast at this
      linear_combination this
    have hv1 : v (((1 + M).det : S) : F) = 1 := by
      rw [hy']
      exact v.map_one_add_of_lt (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hv _ y.2)) hμ)
    exact IsUnit.of_mul_eq_one ⟨_, hinv _ (1 + M).det.2 hv1⟩ (Subtype.ext (mul_inv_cancel₀ (ne_zero_of_valuation_eq_one hv1)))
  let N := φ.mapMatrix (1 + M)⁻¹
  have hEN : E * N = 1 := by rw [← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
  have hNE : N * E = 1 := by rw [← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one]
  refine ⟨fun b hb => ?_, fun f hf => ?_⟩
  · rw [sum_pMonomial_mul_pow_eq_sum_vecMul t' t E hE] at hb
    have h0 : Matrix.vecMul b E = 0 := funext (hI _ hb)
    have : b = 0 := by rw [← Matrix.vecMul_one b, ← hEN, ← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]
    exact fun I => congrFun this I
  · obtain ⟨a, ha, rfl⟩ := hS f hf
    refine ⟨Matrix.vecMul a N, fun I => ?_, ?_⟩
    · exact Subalgebra.sum_mem _ fun J _ => S.mul_mem (ha J) ((1 + M)⁻¹ J I).2
    · rw [sum_pMonomial_mul_pow_eq_sum_vecMul t' t E hE, Matrix.vecMul_vecMul, hNE, Matrix.vecMul_one]

end Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators
