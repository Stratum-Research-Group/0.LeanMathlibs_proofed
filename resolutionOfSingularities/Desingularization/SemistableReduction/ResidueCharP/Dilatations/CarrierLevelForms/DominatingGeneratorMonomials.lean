import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialBlowupIdealConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterDilatedAlgebra
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {F : Type u} [Field F]

theorem prod_zpow_eq_zpow_sum {ι : Type} (s : Finset ι) {a : F} (ha : a ≠ 0) (f : ι → ℤ) : ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ ha, ih]

theorem zpow_toNat_eq_zpow_mul_zpow_neg_toNat {a : F} (ha : a ≠ 0) (n : ℤ) : a ^ n.toNat = a ^ n * a ^ (-n).toNat := by
  rw [← zpow_natCast, ← zpow_natCast a (-n).toNat, ← zpow_add₀ ha]
  congr 1; omega

variable {r : ℕ} {p : F} {γ : Fin r → F}

theorem laurentMonomial_ne_zero (hp : p ≠ 0) (hγ : ∀ i, γ i ≠ 0) (q : ℤ × (Fin r → ℤ)) : laurentMonomial p γ q ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ hp) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hγ i))

theorem laurentMonomial_add (hp : p ≠ 0) (hγ : ∀ i, γ i ≠ 0) (q q' : ℤ × (Fin r → ℤ)) : laurentMonomial p γ (q + q') = laurentMonomial p γ q * laurentMonomial p γ q' := by
  unfold laurentMonomial
  rw [Prod.fst_add, zpow_add₀ hp, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [Prod.snd_add, Pi.add_apply, zpow_add₀ (hγ i)]

theorem laurentMonomial_zero : laurentMonomial p γ 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_zsmul (n : ℤ) (q : ℤ × (Fin r → ℤ)) : laurentMonomial p γ (n • q) = laurentMonomial p γ q ^ n := by
  unfold laurentMonomial
  have h1 : p ^ (n • q).1 = (p ^ q.1) ^ n := by rw [Prod.smul_fst, smul_eq_mul, mul_comm, zpow_mul]
  have h2 : ∏ i, γ i ^ (n • q).2 i = (∏ i, γ i ^ q.2 i) ^ n := by
    rw [← Finset.prod_zpow]
    exact Finset.prod_congr rfl fun i _ => by rw [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]
  rw [h1, h2, mul_zpow]

theorem laurentMonomial_sum (hp : p ≠ 0) (hγ : ∀ i, γ i ≠ 0) {ι : Type} (s : Finset ι) (f : ι → ℤ × (Fin r → ℤ)) : laurentMonomial p γ (∑ k ∈ s, f k) = ∏ k ∈ s, laurentMonomial p γ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, laurentMonomial_add hp hγ, ih]

theorem laurentMonomial_mk_zero (n : ℤ) : laurentMonomial p γ (n, 0) = p ^ n := by simp [laurentMonomial]

theorem laurentMonomial_single (i : Fin r) : laurentMonomial p γ (0, Pi.single i 1) = γ i := by
  unfold laurentMonomial
  rw [zpow_zero, one_mul, Finset.prod_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem laurentMonomial_of_monomial_coords {l : ℕ} (hp : p ≠ 0) {t : Fin l → F} (ht : ∀ k, t k ≠ 0) (n : Fin r → ℤ) (c : Fin r → Fin l → ℤ) (q : ℤ × (Fin r → ℤ)) :
    laurentMonomial p (fun i => p ^ n i * ∏ k, t k ^ c i k) q = p ^ (q.1 + ∑ i, q.2 i * n i) * ∏ k, t k ^ (∑ i, q.2 i * c i k) := by
  unfold laurentMonomial
  have e : ∀ i, (p ^ n i * ∏ k, t k ^ c i k) ^ q.2 i = p ^ (q.2 i * n i) * ∏ k, t k ^ (q.2 i * c i k) := by
    intro i
    rw [mul_zpow, ← zpow_mul, mul_comm (n i), ← Finset.prod_zpow]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by rw [← zpow_mul, mul_comm]
  simp_rw [e]
  rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum _ hp, ← mul_assoc, ← zpow_add₀ hp, Finset.prod_comm]
  congr 1
  exact Finset.prod_congr rfl fun k _ => prod_zpow_eq_zpow_sum _ (ht k) _
end

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

theorem uniformizerForm_ne_zero (L : FunctionFieldForm g K) : L.uniformizerForm ≠ 0 := by
  unfold FunctionFieldFormOver.uniformizerForm
  rw [map_ne_zero_iff _ (algebraMap L.E L.FormField).injective]
  exact fun h => L.ne (congrArg Subtype.val h)

theorem uniformizerForm_mem (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ S := S.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)

variable {ξ R : Subalgebra L.valuation.integer L.FormField}

theorem mul_mem_monomialMultipleIdeal {x x' f f' : L.FormField} (hf : f ∈ monomialMultipleIdeal L ξ x R) (hf' : f' ∈ monomialMultipleIdeal L ξ x' R) : f * f' ∈ monomialMultipleIdeal L ξ (x * x') R := by
  refine ⟨mul_mem hf.1 hf'.1, fun ν hν hR => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hf.2 ν hν hR)
  obtain ⟨a', ha'⟩ := Submodule.mem_span_singleton.1 (hf'.2 ν hν hR)
  refine Submodule.mem_span_singleton.2 ⟨a * a', ?_⟩
  rw [← ha, ← ha']; simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]; ring

theorem one_mem_monomialMultipleIdeal : (1 : L.FormField) ∈ monomialMultipleIdeal L ξ 1 R := ⟨one_mem _, fun _ _ _ => Submodule.mem_span_singleton_self _⟩

theorem pow_mem_monomialMultipleIdeal {x f : L.FormField} (hf : f ∈ monomialMultipleIdeal L ξ x R) : ∀ n : ℕ, f ^ n ∈ monomialMultipleIdeal L ξ (x ^ n) R
  | 0 => by rw [pow_zero, pow_zero]; exact one_mem_monomialMultipleIdeal
  | n + 1 => by rw [pow_succ, pow_succ]; exact mul_mem_monomialMultipleIdeal (pow_mem_monomialMultipleIdeal hf n) hf

theorem prod_mem_monomialMultipleIdeal {ι : Type} (s : Finset ι) {x f : ι → L.FormField} (hf : ∀ i ∈ s, f i ∈ monomialMultipleIdeal L ξ (x i) R) : ∏ i ∈ s, f i ∈ monomialMultipleIdeal L ξ (∏ i ∈ s, x i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one_mem_monomialMultipleIdeal
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_mem_monomialMultipleIdeal (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem self_mem_monomialMultipleIdeal {x : L.FormField} (hx : x ∈ R) : x ∈ monomialMultipleIdeal L ξ x R := ⟨hx, fun _ _ _ => Submodule.mem_span_singleton_self _⟩

variable {D : MonomialData L}

theorem MonomialData.IsAdmissible.monomial_add (hD : D.IsAdmissible ξ) (q q' : ℤ × (Fin D.r → ℤ)) : D.monomial (q + q') = D.monomial q * D.monomial q' := laurentMonomial_add (uniformizerForm_ne_zero L) hD.g0_ne q q'
theorem MonomialData.IsAdmissible.monomial_ne_zero (hD : D.IsAdmissible ξ) (q : ℤ × (Fin D.r → ℤ)) : D.monomial q ≠ 0 := laurentMonomial_ne_zero (uniformizerForm_ne_zero L) hD.g0_ne q
theorem MonomialData.IsAdmissible.generatorMonomial_ne_zero (hD : D.IsAdmissible ξ) (k : Fin D.l) : D.generatorMonomial k ≠ 0 := hD.monomial_ne_zero _

theorem MonomialData.IsAdmissible.baseCoords_eq (hD : D.IsAdmissible ξ) : D.g0 = fun i => L.uniformizerForm ^ D.n i * ∏ k, D.generatorMonomial k ^ D.c i k := by
  funext i
  have h1 : D.monomial (0, Pi.single i 1) = D.g0 i := laurentMonomial_single i
  rw [← h1, hD.rel i, hD.monomial_add]
  congr 1
  · exact laurentMonomial_mk_zero _
  · unfold MonomialData.monomial
    rw [laurentMonomial_sum (uniformizerForm_ne_zero L) hD.g0_ne]
    exact Finset.prod_congr rfl fun k _ => laurentMonomial_zsmul _ _

theorem MonomialData.IsAdmissible.generatorMonomial_eq (hD : D.IsAdmissible ξ) (k : Fin D.l) : D.generatorMonomial k = L.uniformizerForm ^ D.constantCoeff k * ∏ k', D.generatorMonomial k' ^ D.coefMatrix k k' := by
  have := laurentMonomial_of_monomial_coords (uniformizerForm_ne_zero L) hD.generatorMonomial_ne_zero D.n D.c (D.q k)
  rw [← hD.baseCoords_eq] at this
  exact this

theorem MonomialData.IsAdmissible.monomial_dominatingGenerator_eq (hD : D.IsAdmissible ξ) (k : Fin D.l) : D.monomial (D.dominatingGenerator k) = L.uniformizerForm ^ (D.constantCoeff k).toNat * ∏ k', D.generatorMonomial k' ^ (D.coefMatrix k k').toNat := by
  unfold MonomialData.dominatingGenerator
  rw [hD.monomial_add]
  congr 1
  · show laurentMonomial _ _ _ = _
    rw [laurentMonomial_mk_zero, ← zpow_natCast]; congr 1; omega
  · unfold MonomialData.monomial
    rw [laurentMonomial_sum (uniformizerForm_ne_zero L) hD.g0_ne]
    refine Finset.prod_congr rfl fun k' _ => ?_
    rw [laurentMonomial_zsmul, ← zpow_natCast]
    show D.generatorMonomial k' ^ _ = _
    congr 1; omega

theorem MonomialData.IsAdmissible.monomial_dominatingGenerator_eq_generatorMonomial_mul (hD : D.IsAdmissible ξ) (k : Fin D.l) : D.monomial (D.dominatingGenerator k) = D.generatorMonomial k * L.uniformizerForm ^ (-(D.constantCoeff k)).toNat * ∏ k', D.generatorMonomial k' ^ (-(D.coefMatrix k k')).toNat := by
  rw [hD.monomial_dominatingGenerator_eq, zpow_toNat_eq_zpow_mul_zpow_neg_toNat (uniformizerForm_ne_zero L)]
  have : ∏ k', D.generatorMonomial k' ^ (D.coefMatrix k k').toNat = (∏ k', D.generatorMonomial k' ^ D.coefMatrix k k') * ∏ k', D.generatorMonomial k' ^ (-(D.coefMatrix k k')).toNat := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => zpow_toNat_eq_zpow_mul_zpow_neg_toNat (hD.generatorMonomial_ne_zero k') _
  rw [this]
  conv_rhs => rw [hD.generatorMonomial_eq k]
  ring
end

section
variable {X : DilatationContext g} {D : MonomialData X.L} {h : X.L.FormField → X.L.FormField} {R : Subalgebra X.L.valuation.integer X.L.FormField}

theorem hMinus_mem_monomialMultipleIdeal (hD : D.IsAdmissible X.ξ) (hh : ∀ k, h (D.generatorMonomial k) ∈ monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) R) (k : Fin D.l) : hMinus D h k ∈ monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R := by
  rw [hD.monomial_dominatingGenerator_eq]
  exact mul_mem_monomialMultipleIdeal (self_mem_monomialMultipleIdeal (pow_mem (uniformizerForm_mem _ _) _)) (prod_mem_monomialMultipleIdeal _ fun k' _ => pow_mem_monomialMultipleIdeal (hh k') _)

theorem hPlus_mem_monomialMultipleIdeal (hD : D.IsAdmissible X.ξ) (hh : ∀ k, h (D.generatorMonomial k) ∈ monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) R) (k : Fin D.l) : hPlus D h k ∈ monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R := by
  rw [hD.monomial_dominatingGenerator_eq_generatorMonomial_mul]
  exact mul_mem_monomialMultipleIdeal (mul_mem_monomialMultipleIdeal (hh k) (self_mem_monomialMultipleIdeal (pow_mem (uniformizerForm_mem _ _) _))) (prod_mem_monomialMultipleIdeal _ fun k' _ => pow_mem_monomialMultipleIdeal (hh k') _)

theorem hMinus_ne_zero (hh : ∀ k, h (D.generatorMonomial k) ≠ 0) (k : Fin D.l) : hMinus D h k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (uniformizerForm_ne_zero _)) (Finset.prod_ne_zero_iff.2 fun k' _ => pow_ne_zero _ (hh k'))

theorem hPlus_ne_zero (hh : ∀ k, h (D.generatorMonomial k) ≠ 0) (k : Fin D.l) : hPlus D h k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (hh k) (pow_ne_zero _ (uniformizerForm_ne_zero _))) (Finset.prod_ne_zero_iff.2 fun k' _ => pow_ne_zero _ (hh k'))

theorem levelMonomial_generator_eq (hh : ∀ k, h (D.generatorMonomial k) ≠ 0) (k : Fin D.l) : levelMonomial D h (D.q k) = X.L.uniformizerForm ^ D.constantCoeff k * ∏ k', h (D.generatorMonomial k') ^ D.coefMatrix k k' :=
  laurentMonomial_of_monomial_coords (uniformizerForm_ne_zero _) hh D.n D.c (D.q k)

theorem latticeGenerator_ne_zero (hh : ∀ k, h (D.generatorMonomial k) ≠ 0) (i : Fin D.r) : latticeGenerator D h i ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (uniformizerForm_ne_zero _)) (Finset.prod_ne_zero_iff.2 fun k' _ => zpow_ne_zero _ (hh k'))

theorem levelMonomial_ne_zero (hh : ∀ k, h (D.generatorMonomial k) ≠ 0) (q : ℤ × (Fin D.r → ℤ)) : levelMonomial D h q ≠ 0 := laurentMonomial_ne_zero (uniformizerForm_ne_zero _) (latticeGenerator_ne_zero hh) q

theorem mul_hMinus_eq_levelMonomial_mul_hPlus (hh : ∀ k, h (D.generatorMonomial k) ≠ 0) (k : Fin D.l) : h (D.generatorMonomial k) * hMinus D h k = levelMonomial D h (D.q k) * hPlus D h k := by
  unfold hMinus hPlus
  rw [levelMonomial_generator_eq hh, zpow_toNat_eq_zpow_mul_zpow_neg_toNat (uniformizerForm_ne_zero X.L)]
  have : ∏ k', h (D.generatorMonomial k') ^ (D.coefMatrix k k').toNat = (∏ k', h (D.generatorMonomial k') ^ D.coefMatrix k k') * ∏ k', h (D.generatorMonomial k') ^ (-(D.coefMatrix k k')).toNat := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => zpow_toNat_eq_zpow_mul_zpow_neg_toNat (hh k') _
  rw [this]; ring
end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
