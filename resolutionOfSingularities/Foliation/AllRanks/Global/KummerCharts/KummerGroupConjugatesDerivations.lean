import Foliation.AllRanks.Global.KummerCharts.KummerChartReductionToDerivations
import Foliation.Algebra.DerivationAlgebraicExtension

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section Coeffs

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_combination_coeffs_mem_of_sum_mem (K L : IntermediateField k E) (hKL : ∀ x ∈ K, x ∈ L) {X ι : Type*} [DecidableEq ι]
    (s : Finset ι) : ∀ (f : ι → X → E) (b : ι → E), (∀ i x, f i x ∈ K) → (∀ x, ∑ i ∈ s, b i * f i x ∈ L) →
      ∃ b' : ι → E, (∀ i, b' i ∈ L) ∧ ∀ x, ∑ i ∈ s, b' i * f i x = ∑ i ∈ s, b i * f i x := by
  induction s using Finset.induction_on with
  | empty => intro f b _ _; exact ⟨fun _ => 0, fun _ => zero_mem _, fun _ => by simp⟩
  | insert j s hjs ih =>
    intro f b hf hb
    by_cases h0 : ∀ x, f j x = 0
    · have hb' : ∀ x, ∑ i ∈ s, b i * f i x ∈ L := by
        intro x
        have := hb x
        rwa [Finset.sum_insert hjs, h0 x, mul_zero, zero_add] at this
      obtain ⟨b', hb'L, hb'eq⟩ := ih f b hf hb'
      refine ⟨b', hb'L, fun x => ?_⟩
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs, h0 x, mul_zero, mul_zero, zero_add, zero_add, hb'eq x]
    · push_neg at h0
      obtain ⟨x0, hx0⟩ := h0
      set S : X → E := fun x => ∑ i ∈ insert j s, b i * f i x with hS
      set c := S x0 / f j x0 with hc
      have hcL : c ∈ L := div_mem (hb x0) (hKL _ (hf j x0))
      let g : ι → X → E := fun i x => f i x - f i x0 / f j x0 * f j x
      have hg : ∀ i x, g i x ∈ K := fun i x =>
        sub_mem (hf i x) (mul_mem (div_mem (hf i x0) (hf j x0)) (hf j x))
      have hsum : ∀ (d : ι → E) (x : X), ∑ i ∈ s, d i * g i x =
          ∑ i ∈ s, d i * f i x - (∑ i ∈ s, d i * f i x0) / f j x0 * f j x := by
        intro d x
        simp only [g, mul_sub, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      have hSx : ∀ x, S x = b j * f j x + ∑ i ∈ s, b i * f i x := fun x => by
        simp only [hS, Finset.sum_insert hjs]
      have hbg : ∀ x, ∑ i ∈ s, b i * g i x = S x - c * f j x := by
        intro x
        rw [hsum, hc, hSx x, hSx x0]
        field_simp
        ring
      have hbgL : ∀ x, ∑ i ∈ s, b i * g i x ∈ L := fun x => by
        rw [hbg]; exact sub_mem (hb x) (mul_mem hcL (hKL _ (hf j x)))
      obtain ⟨b', hb'L, hb'eq⟩ := ih g b hg hbgL
      let b'' : ι → E := fun i => if i = j then c - (∑ l ∈ s, b' l * f l x0) / f j x0 else b' i
      have hb''s : ∀ i ∈ s, b'' i = b' i := fun i hi => by
        have hij : i ≠ j := fun h : i = j => hjs (h ▸ hi)
        simp only [b'', if_neg hij]
      refine ⟨b'', fun i => ?_, fun x => ?_⟩
      · simp only [b'']
        split_ifs
        · exact sub_mem hcL (div_mem (sum_mem fun l _ => mul_mem (hb'L l) (hKL _ (hf l x0)))
            (hKL _ (hf j x0)))
        · exact hb'L i
      · rw [Finset.sum_insert hjs, Finset.sum_congr rfl (fun i hi => by rw [hb''s i hi])]
        have h1 := hb'eq x
        rw [hsum, hsum] at h1
        have h2 := hbg x
        rw [hsum] at h2
        simp only [b'', if_pos rfl]
        have : ∑ i ∈ s, b' i * f i x = ∑ i ∈ s, b i * f i x - (∑ i ∈ s, b i * f i x0) / f j x0 * f j x +
            (∑ i ∈ s, b' i * f i x0) / f j x0 * f j x := by rw [← h1]; ring
        rw [this]
        have h4 := hSx x0
        show (c - (∑ l ∈ s, b' l * f l x0) / f j x0) * f j x + _ = ∑ i ∈ insert j s, b i * f i x
        rw [Finset.sum_insert hjs, hc, h4]
        field_simp
        ring

end Coeffs

section DerConj

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

noncomputable def derivationRestrictToSubfield {K : IntermediateField k E} (L : IntermediateField K E) (η : Derivation k E E) :
    Derivation k L E where
  toFun x := η (x : E)
  map_add' x y := η.map_add (x : E) (y : E)
  map_smul' c x := η.map_smul c (x : E)
  map_one_eq_zero' := η.map_one_eq_zero
  leibniz' a b := by
    change η ((a : E) * (b : E)) = (a : E) * η (b : E) + (b : E) * η (a : E)
    rw [← smul_eq_mul (a : E), ← smul_eq_mul (b : E)]
    exact η.leibniz (a : E) (b : E)

theorem derivationRestrictToSubfield_apply {K : IntermediateField k E} (L : IntermediateField K E) (η : Derivation k E E) (x : L) :
    derivationRestrictToSubfield L η x = η (x : E) := rfl

noncomputable def derivationToAmbient {K : IntermediateField k E} (L : IntermediateField K E) (D : Derivation k L L) :
    Derivation k L E where
  toFun x := ((D x : L) : E)
  map_add' x y := by rw [_root_.map_add]; rfl
  map_smul' c x := by
    change ((D (c • x) : L) : E) = c • ((D x : L) : E)
    rw [D.map_smul]; rfl
  map_one_eq_zero' := by
    change ((D 1 : L) : E) = 0
    rw [D.map_one_eq_zero]; rfl
  leibniz' a b := by
    change ((D (a * b) : L) : E) = (a : E) * ((D b : L) : E) + (b : E) * ((D a : L) : E)
    rw [D.leibniz]; rfl

theorem derivationToAmbient_apply {K : IntermediateField k E} (L : IntermediateField K E) (D : Derivation k L L) (x : L) :
    derivationToAmbient L D x = ((D x : L) : E) := rfl

noncomputable def conjDerivationByAlgEquiv {K : IntermediateField k E} {L : IntermediateField K E} (σ : L ≃ₐ[K] L)
    (D : Derivation k L L) : Derivation k L L where
  toFun x := σ (D (σ.symm x))
  map_add' x y := by rw [_root_.map_add, _root_.map_add, _root_.map_add]
  map_smul' c x := by
    have h1 : σ.symm (c • x) = c • σ.symm x := by
      rw [Algebra.smul_def, Algebra.smul_def, _root_.map_mul, IsScalarTower.algebraMap_apply k K L, σ.symm.commutes]
    have h2 : ∀ y : L, σ (c • y) = c • σ y := fun y => by
      rw [Algebra.smul_def, Algebra.smul_def, _root_.map_mul, IsScalarTower.algebraMap_apply k K L, σ.commutes]
    change σ (D (σ.symm (c • x))) = c • σ (D (σ.symm x))
    rw [h1, D.map_smul, h2]
  map_one_eq_zero' := by
    change σ (D (σ.symm 1)) = 0
    rw [_root_.map_one σ.symm, D.map_one_eq_zero, _root_.map_zero]
  leibniz' a b := by
    change σ (D (σ.symm (a * b))) = a * σ (D (σ.symm b)) + b * σ (D (σ.symm a))
    rw [_root_.map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]

theorem conjDerivationByAlgEquiv_apply {K : IntermediateField k E} {L : IntermediateField K E} (σ : L ≃ₐ[K] L)
    (D : Derivation k L L) (x : L) : conjDerivationByAlgEquiv σ D x = σ (D (σ.symm x)) := rfl

theorem derivation_eq_of_isAlgebraic_of_eqOn_base [CharZero k] {K : IntermediateField k E} (L : IntermediateField K E)
    [Algebra.IsAlgebraic K L] (η η' : Derivation k E E) (h : ∀ a : K, η a = η' a) (x : L) :
    η (x : E) = η' (x : E) := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := Algebra.derivation_eq_zero_of_isAlgebraic (R := k) (E := K) (F' := L) (M := E) (derivationRestrictToSubfield L η - derivationRestrictToSubfield L η')
    (fun c => by
      rw [Derivation.sub_apply, derivationRestrictToSubfield_apply, derivationRestrictToSubfield_apply, sub_eq_zero]
      exact h c) (Algebra.IsAlgebraic.isAlgebraic x)
  rw [Derivation.sub_apply, derivationRestrictToSubfield_apply, derivationRestrictToSubfield_apply, sub_eq_zero] at this
  exact this

theorem exists_derivation_kummerExtension_commute_kummerGroup [CharZero k] [IsAlgClosed E] (K : IntermediateField k E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ)
    (h : Fin t → E) (e : Fin t → ℕ) (hG : ∀ i, G i ∈ K) (hh : ∀ a, h a ∈ K) (hm : 0 < m) (he : ∀ a, 0 < e a)
    (η : Derivation k E E) (D : Derivation k K K) (hηD : ∀ a : K, η a = D a) :
    ∃ D' : Derivation k (kummerExtension K G m h e) (kummerExtension K G m h e),
      (∀ x : kummerExtension K G m h e, η (x : E) = D' x) ∧
      ∀ (σ : KummerGroup K G m h e) (x : kummerExtension K G m h e), D' (σ x) = σ (D' x) := by
  set L := kummerExtension K G m h e
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI := kummerExtension_finiteDimensional K G m h e hG hh hm he
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite _ _
  let DL : Derivation k K L := (Algebra.linearMap K L).compDer D
  obtain ⟨D', hD'⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := K) (F' := L) (M := L) DL
  have hD'K : ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a) := by
    intro a
    have := congrArg (fun D0 : Derivation k K L => D0 a) hD'
    simpa [DL] using this

  have hηD' : ∀ x : L, η (x : E) = D' x := by
    intro x
    have := Algebra.derivation_eq_zero_of_isAlgebraic (R := k) (E := K) (F' := L) (M := E) (derivationRestrictToSubfield L η - derivationToAmbient L D')
      (fun c => by
        rw [Derivation.sub_apply, derivationRestrictToSubfield_apply, derivationToAmbient_apply, sub_eq_zero, hD'K]
        exact hηD c) (Algebra.IsAlgebraic.isAlgebraic x)
    rw [Derivation.sub_apply, derivationRestrictToSubfield_apply, derivationToAmbient_apply, sub_eq_zero] at this
    exact this
  refine ⟨D', hηD', fun σ x => ?_⟩
  have := Algebra.derivation_eq_zero_of_isAlgebraic (R := k) (E := K) (F' := L) (M := L) (D' - conjDerivationByAlgEquiv σ D')
    (fun c => by
      rw [Derivation.sub_apply, conjDerivationByAlgEquiv_apply, sub_eq_zero, AlgEquiv.commutes, hD'K, AlgEquiv.commutes])
    (Algebra.IsAlgebraic.isAlgebraic (σ x))
  rw [Derivation.sub_apply, conjDerivationByAlgEquiv_apply, sub_eq_zero, AlgEquiv.symm_apply_apply] at this
  exact this

end DerConj

section K7c

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kummerAct_map_sum {K : IntermediateField k E} {r' t : ℕ} {G : Fin r' → E} {m : ℕ} {h : Fin t → E}
    {e : Fin t → ℕ} (σ : KummerGroup K G m h e) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → E)
    (hf : ∀ i, f i ∈ kummerExtension K G m h e) : kummerAct σ (∑ i ∈ s, f i) = ∑ i ∈ s, kummerAct σ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact kummerAct_of_mem_base σ (zero_mem K)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, kummerAct_map_add σ (hf j) (sum_mem fun i _ => hf i), ih]

theorem derivation_sum_smul_apply {n : ℕ} (c : Fin n → E) (g : Fin n → Derivation k E E) (x : E) :
    (∑ i, c i • g i) x = ∑ i, c i * g i x := by
  have : ∀ s : Finset (Fin n), (∑ i ∈ s, c i • g i) x = ∑ i ∈ s, c i * g i x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih,
        smul_eq_mul]
  exact this _

theorem exists_kummerAct_conj_derivation_kummerChart (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (A : Subalgebra k E)
    (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) :
    KummerGroupConjugatesDerivations K F A piA G m h e := by
  classical
  intro hD σ θ hθ hθπ
  haveI := hD.isAlgClosed_base; haveI := hD.charZero_base; haveI := hD.isAlgClosed_ambient
  have hG : ∀ i, G i ∈ K := fun i => (hD.frame_mem_ne_zero i).1
  have hh : ∀ a, h a ∈ K := fun a => (hD.equation_mem_ne_zero a).1
  haveI := kummerExtension_finiteDimensional K G m h e hG hh hD.rootDegree_pos hD.equationOrder_pos
  haveI : Algebra.IsAlgebraic K (kummerExtension K G m h e) := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨θt, hθtFE, hθt⟩ := hθ
  have hθtFE' := hθtFE
  rw [extendedFoliation, Submodule.mem_span_set'] at hθtFE'
  obtain ⟨n, c, g, hsum⟩ := hθtFE'
  have hg : ∀ i, ∃ D ∈ F, ∀ a : K, (g i : Derivation k E E) a = D a := fun i => (g i).2
  choose D hDF hgD using hg

  have hθL : ∀ x ∈ kummerField K G m h e, θt x ∈ kummerField K G m h e := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := exists_kummerChart_div_eq K A piA G m h e hD x hx
    have h1 := θt.leibniz (a / b) b
    rw [div_mul_cancel₀ _ hb0, smul_eq_mul, smul_eq_mul] at h1
    have ha' : θt a ∈ kummerField K G m h e := by
      rw [show θt a = θt ((⟨a, ha⟩ : kummerChart K A G m h e) : E) from rfl, hθt]; exact (θ ⟨a, ha⟩).2.2
    have hb' : θt b ∈ kummerField K G m h e := by
      rw [show θt b = θt ((⟨b, hb⟩ : kummerChart K A G m h e) : E) from rfl, hθt]; exact (θ ⟨b, hb⟩).2.2
    have hab : a / b ∈ kummerField K G m h e := div_mem (ha.2 : a ∈ kummerField K G m h e) hb.2
    have : θt (a / b) = (θt a - a / b * θt b) / b := by
      rw [h1]; field_simp; ring
    rw [this]
    exact div_mem (sub_mem ha' (mul_mem hab hb')) hb.2

  have hθtK : ∀ a : K, θt a = ∑ i, c i * ((D i a : K) : E) := by
    intro a
    rw [← hsum, derivation_sum_smul_apply]
    exact Finset.sum_congr rfl (fun i _ => by rw [hgD i a])
  obtain ⟨d, hdL, hdeq⟩ := exists_combination_coeffs_mem_of_sum_mem K (kummerField K G m h e) (fun x hx => mem_kummerField_of_mem K G m h e hx)
    (Finset.univ : Finset (Fin n)) (fun i (a : K) => ((D i a : K) : E)) c (fun i a => (D i a).2)
    (fun a => by rw [← hθtK]; exact hθL _ (mem_kummerField_of_mem K G m h e a.2))
  let θh : Derivation k E E := ∑ i, d i • (g i : Derivation k E E)
  have hθhK : ∀ a : K, θh a = θt a := by
    intro a
    rw [derivation_sum_smul_apply, hθtK, ← hdeq a]
    exact Finset.sum_congr rfl (fun i _ => by rw [hgD i a])
  have hθhL : ∀ x : kummerExtension K G m h e, θh (x : E) = θt (x : E) :=
    derivation_eq_of_isAlgebraic_of_eqOn_base (kummerExtension K G m h e) θh θt hθhK

  choose D' hD'1 hD'2 using fun i => exists_derivation_kummerExtension_commute_kummerGroup K G m h e hG hh hD.rootDegree_pos hD.equationOrder_pos (g i : Derivation k E E) (D i) (hgD i)
  have hgσ : ∀ i, ∀ x ∈ kummerExtension K G m h e, (g i : Derivation k E E) (kummerAct σ x) = kummerAct σ ((g i : Derivation k E E) x) := by
    intro i x hx
    rw [kummerAct_eq_of_mem σ hx, hD'1 i, hD'1 i ⟨x, hx⟩, hD'2 i σ ⟨x, hx⟩, kummerAct_coe]
  have hgL : ∀ i, ∀ x ∈ kummerExtension K G m h e, (g i : Derivation k E E) x ∈ kummerExtension K G m h e := by
    intro i x hx
    rw [show x = ((⟨x, hx⟩ : kummerExtension K G m h e) : E) from rfl, hD'1 i]
    exact (D' i ⟨x, hx⟩).2

  let θt' : Derivation k E E := ∑ i, kummerAct σ (d i) • (g i : Derivation k E E)
  have hθt'FE : θt' ∈ extendedFoliation K F := by
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (g i).2))
  have hkey : ∀ x ∈ kummerExtension K G m h e, θt' (kummerAct σ x) = kummerAct σ (θt x) := by
    intro x hx
    rw [derivation_sum_smul_apply, ← hθhL ⟨x, hx⟩, derivation_sum_smul_apply]
    rw [kummerAct_map_sum σ Finset.univ _ (fun i => mul_mem (hdL i) (hgL i x hx))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hgσ i x hx, kummerAct_map_mul σ (hdL i) (hgL i x hx)]
  have hinv : ∀ y ∈ kummerExtension K G m h e, kummerAct σ (kummerAct σ⁻¹ y) = y := by
    intro y hy
    rw [← kummerAct_mul σ σ⁻¹ hy, mul_inv_cancel, kummerAct_one]
  have hmemC : ∀ y ∈ kummerChart K A G m h e, θt' y ∈ kummerChart K A G m h e := by
    intro y hy
    have hx := kummerAct_mem_kummerChart K A G m h e hD.mem_functionField σ⁻¹ hy
    rw [← hinv y hy.2, hkey _ hx.2]
    rw [show θt (kummerAct σ⁻¹ y) = ((θ ⟨_, hx⟩ : kummerChart K A G m h e) : E) from hθt ⟨_, hx⟩]
    exact kummerAct_mem_kummerChart K A G m h e hD.mem_functionField σ (θ ⟨_, hx⟩).2
  let θ' : Derivation k (kummerChart K A G m h e) (kummerChart K A G m h e) :=
    { toFun := fun y => ⟨θt' y, hmemC y y.2⟩
      map_add' := fun x y => Subtype.ext (θt'.map_add (x : E) (y : E))
      map_smul' := fun c x => Subtype.ext (θt'.map_smul c (x : E))
      map_one_eq_zero' := Subtype.ext (θt'.map_one_eq_zero)
      leibniz' := fun a b => Subtype.ext (by
        change θt' ((a : E) * (b : E)) = (a : E) * θt' (b : E) + (b : E) * θt' (a : E)
        rw [← smul_eq_mul (a : E), ← smul_eq_mul (b : E)]
        exact θt'.leibniz (a : E) (b : E)) }
  have hθ'y : ∀ y : kummerChart K A G m h e, ((θ' y : kummerChart K A G m h e) : E) = θt' y := fun _ => rfl
  have heq : ∀ x y : kummerChart K A G m h e, (y : E) = kummerAct σ x →
      ((θ' y : kummerChart K A G m h e) : E) = kummerAct σ (θ x) := by
    intro x y hxy
    rw [hθ'y, hxy, hkey _ x.2.2, hθt]
  refine ⟨θ', ⟨θt', hθt'FE, fun s => rfl⟩, fun y hy => ?_, heq⟩
  have hx := kummerAct_mem_kummerChart K A G m h e hD.mem_functionField σ⁻¹ y.2
  let x : kummerChart K A G m h e := ⟨_, hx⟩
  have hxπ : x ∈ kummerChartExtIdeal K A piA G m h e := kummerAct_mem_kummerChartExtIdeal K A piA G m h e hD.mem_functionField σ⁻¹ y x rfl hy
  have hyx : (y : E) = kummerAct σ x := (hinv y y.2.2).symm
  exact kummerAct_mem_kummerChartExtIdeal K A piA G m h e hD.mem_functionField σ (θ x) (θ' y) (heq x y hyx) (hθπ x hxπ)

theorem kummerGroup_acts_on_kummerChart_ideal_derivations_valuations (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (A : Subalgebra k E)
    (piA : Ideal A) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) :
    KummerGroupActsOnChart K F A piA G m h e :=
  kummerGroupActsOnChart_of_conjugatesDerivations K F A piA G m h e (exists_kummerAct_conj_derivation_kummerChart K F A piA G m h e)

end K7c

theorem kummerChart_elementary_properties : KummerChartElementaryProperties.{u} :=
  kummerChartElementaryProperties_of_conjugatesDerivations (fun k E _ _ _ K F A piA _ _ G m h e => exists_kummerAct_conj_derivation_kummerChart K F A piA G m h e)

end Foliation.AllRanks.Global.KummerCharts
