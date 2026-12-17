import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions

namespace Foliation.Curves.Local.NormalModule

noncomputable section

open Finset Matrix
open Derivations

section Val
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]

theorem nu_zero_eq_top : addVal (0 : Ω) = ⊤ := by simp [addVal]

theorem nu_eq_neg_log_norm' {a : Ω} (ha : a ≠ 0) : addVal a = ((-Real.log ‖a‖ : ℝ) : EReal) := by
  simp [addVal, ha]

theorem nu_ne_bot_apply (a : Ω) : addVal a ≠ ⊥ := by
  by_cases ha : a = 0
  · simp [addVal, ha]
  · rw [nu_eq_neg_log_norm' ha]; exact EReal.coe_ne_bot _

theorem nu_eq_top_iff {a : Ω} : addVal a = ⊤ ↔ a = 0 := by
  by_cases ha : a = 0
  · simp [ha, nu_zero_eq_top]
  · rw [nu_eq_neg_log_norm' ha]; simp [ha]

theorem nu_neg_eq_nu (a : Ω) : addVal (-a) = addVal a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [nu_eq_neg_log_norm' (neg_ne_zero.2 ha), nu_eq_neg_log_norm' ha, norm_neg]

theorem nu_one : addVal (1 : Ω) = 0 := by simp [addVal]

theorem nu_mul_eq_add_nu (a b : Ω) : addVal (a * b) = addVal a + addVal b := by
  by_cases ha : a = 0
  · simp [ha, nu_zero_eq_top, EReal.top_add_of_ne_bot (nu_ne_bot_apply b)]
  by_cases hb : b = 0
  · simp [hb, nu_zero_eq_top, EReal.add_top_of_ne_bot (nu_ne_bot_apply a)]
  rw [nu_eq_neg_log_norm' (mul_ne_zero ha hb), nu_eq_neg_log_norm' ha, nu_eq_neg_log_norm' hb, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb), ← EReal.coe_add]
  congr 1
  ring

theorem min_nu_le_nu_add' (a b : Ω) : Min.min (addVal a) (addVal b) ≤ addVal (a + b) := by
  by_cases hab : a + b = 0
  · simp [hab, nu_zero_eq_top]
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [nu_eq_neg_log_norm' ha, nu_eq_neg_log_norm' hb, nu_eq_neg_log_norm' hab]
  have hn := IsUltrametricDist.norm_add_le_max a b
  have hpos : 0 < ‖a + b‖ := norm_pos_iff.2 hab
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rw [max_eq_right h] at hn
    refine le_trans (min_le_right _ _) ?_
    exact_mod_cast neg_le_neg (Real.log_le_log hpos hn)
  · rw [max_eq_left h] at hn
    refine le_trans (min_le_left _ _) ?_
    exact_mod_cast neg_le_neg (Real.log_le_log hpos hn)

theorem le_nu_sum' {ι : Type*} (s : Finset ι) (f : ι → Ω) (c : EReal) (h : ∀ i ∈ s, c ≤ addVal (f i)) :
    c ≤ addVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nu_zero_eq_top]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact le_trans (_root_.le_min (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (min_nu_le_nu_add' _ _)

theorem lt_nu_sum' {ι : Type*} (s : Finset ι) (f : ι → Ω) (c : ℝ)
    (h : ∀ i ∈ s, (c : EReal) < addVal (f i)) : (c : EReal) < addVal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nu_zero_eq_top]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_lt_of_le (lt_min (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (min_nu_le_nu_add' _ _)

theorem zero_le_nu_iff {a : Ω} : 0 ≤ addVal a ↔ ‖a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha, nu_zero_eq_top]
  rw [nu_eq_neg_log_norm' ha, EReal.coe_nonneg, neg_nonneg]
  exact Real.log_nonpos_iff (norm_nonneg _)

theorem zero_lt_nu_iff {a : Ω} : 0 < addVal a ↔ ‖a‖ < 1 := by
  by_cases ha : a = 0
  · simp [ha, nu_zero_eq_top]
  rw [nu_eq_neg_log_norm' ha, EReal.coe_pos, neg_pos]
  exact Real.log_neg_iff (norm_pos_iff.2 ha)

end Val

section MatNu
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]
variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

def minEntryVal (A : Matrix m n Ω) : EReal :=
  (Finset.univ : Finset (m × n)).inf (fun q => addVal (A q.1 q.2))

theorem le_minEntryVal_iff {A : Matrix m n Ω} {c : EReal} :
    c ≤ minEntryVal A ↔ ∀ i j, c ≤ addVal (A i j) := by
  unfold minEntryVal
  rw [Finset.le_inf_iff]
  constructor
  · intro h i j; exact h (i, j) (Finset.mem_univ _)
  · intro h q _; exact h q.1 q.2

theorem minEntryVal_le (A : Matrix m n Ω) (i : m) (j : n) : minEntryVal A ≤ addVal (A i j) :=
  le_minEntryVal_iff.1 le_rfl i j

theorem lt_minEntryVal_iff {A : Matrix m n Ω} {c : ℝ} :
    (c : EReal) < minEntryVal A ↔ ∀ i j, (c : EReal) < addVal (A i j) := by
  constructor
  · intro h i j; exact lt_of_lt_of_le h (minEntryVal_le A i j)
  · intro h
    unfold minEntryVal
    rw [Finset.lt_inf_iff (EReal.coe_lt_top c)]
    intro q _; exact h q.1 q.2

theorem minEntryVal_zero : minEntryVal (0 : Matrix m n Ω) = ⊤ := by
  refine le_antisymm le_top (le_minEntryVal_iff.2 fun i j => ?_)
  simp [nu_zero_eq_top]

theorem min_minEntryVal_le_minEntryVal_add (A B : Matrix m n Ω) : Min.min (minEntryVal A) (minEntryVal B) ≤ minEntryVal (A + B) :=
  le_minEntryVal_iff.2 fun i j =>
    le_trans (min_le_min (minEntryVal_le A i j) (minEntryVal_le B i j)) (min_nu_le_nu_add' _ _)

theorem minEntryVal_neg (A : Matrix m n Ω) : minEntryVal (-A) = minEntryVal A := by
  apply le_antisymm
  · refine le_minEntryVal_iff.2 fun i j => ?_
    have := minEntryVal_le (-A) i j
    simpa [nu_neg_eq_nu] using this
  · refine le_minEntryVal_iff.2 fun i j => ?_
    simpa [nu_neg_eq_nu] using minEntryVal_le A i j

theorem min_minEntryVal_le_minEntryVal_sub (A B : Matrix m n Ω) : Min.min (minEntryVal A) (minEntryVal B) ≤ minEntryVal (A - B) := by
  rw [sub_eq_add_neg, ← minEntryVal_neg B]
  exact min_minEntryVal_le_minEntryVal_add A (-B)

theorem minEntryVal_add_le_minEntryVal_mul (A : Matrix m n Ω) (B : Matrix n p Ω) :
    minEntryVal A + minEntryVal B ≤ minEntryVal (A * B) := by
  refine le_minEntryVal_iff.2 fun i j => ?_
  rw [Matrix.mul_apply]
  refine le_nu_sum' _ _ _ fun l _ => ?_
  rw [nu_mul_eq_add_nu]
  exact add_le_add (minEntryVal_le A i l) (minEntryVal_le B l j)

theorem add_minEntryVal_le_minEntryVal_map (A : Matrix m n Ω) (F : Ω → Ω) (c : ℝ)
    (hF : ∀ g, (c : EReal) + addVal g ≤ addVal (F g)) : (c : EReal) + minEntryVal A ≤ minEntryVal (A.map F) :=
  le_minEntryVal_iff.2 fun i j =>
    le_trans (add_le_add le_rfl (minEntryVal_le A i j)) (hF (A i j))

end MatNu

section MatAct
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

def matAct (A : Matrix ι κ R) (v : κ → M) : ι → M := fun i => ∑ j, A i j • v j

theorem matAct_mul (A : Matrix ι κ R) (B : Matrix κ μ R) (v : μ → M) :
    matAct (A * B) v = matAct A (matAct B v) := by
  funext i
  simp only [matAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, SemigroupAction.mul_smul]
  exact Finset.sum_comm

theorem matAct_one [DecidableEq ι] (v : ι → M) : matAct (1 : Matrix ι ι R) v = v := by
  funext i
  simp [matAct, Matrix.one_apply]

theorem matAct_add (A B : Matrix ι κ R) (v : κ → M) :
    matAct (A + B) v = matAct A v + matAct B v := by
  funext i
  simp [matAct, add_smul, Finset.sum_add_distrib]

end MatAct

section Connection
variable {k KK : Type*} [Field k] [Field KK] [Algebra k KK]
variable {MM : Type*} [AddCommGroup MM] [Module KK MM]

def IsConnection (Dhat : Derivation k KK KK) (nabla : MM →+ MM) : Prop :=
  ∀ (g : KK) (m : MM), nabla (g • m) = Dhat g • m + g • nabla m

theorem IsConnection.restrict {Dhat : Derivation k KK KK} {nabla : MM →+ MM}
    (h : IsConnection Dhat nabla) (N : Submodule KK MM) (hN : ∀ m ∈ N, nabla m ∈ N) :
    ∃ nablaN : N →+ N, (∀ m : N, (nablaN m : MM) = nabla m) ∧ IsConnection Dhat nablaN := by
  refine ⟨AddMonoidHom.mk' (fun m => ⟨nabla m, hN m m.2⟩) (fun a b => by ext; simp), fun m => rfl, ?_⟩
  intro g m
  ext
  simp [h g m]

theorem IsConnection.transport {P : Type*} [AddCommGroup P] [Module KK P]
    {Dhat : Derivation k KK KK} {nabla : MM →+ MM} (h : IsConnection Dhat nabla) (e : MM ≃ₗ[KK] P) :
    IsConnection Dhat
      ((e.toLinearMap.toAddMonoidHom).comp (nabla.comp e.symm.toLinearMap.toAddMonoidHom)) := by
  intro g m
  simp [h g]

end Connection

section Companion
variable {KK : Type*} [Field KK]

def companion {n : ℕ} (α : Fin n → KK) : Matrix (Fin n) (Fin n) KK :=
  fun i j => if (i : ℕ) + 1 < n then (if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) else -α j

variable {MM : Type*} [AddCommGroup MM] [Module KK MM]

theorem nabla_iterate_eq_matAct_companion {n : ℕ} (nabla : MM →+ MM) (ω : MM) (α : Fin n → KK)
    (hlast : (⇑nabla)^[n] ω = -∑ q : Fin n, α q • (⇑nabla)^[q] ω) (i : Fin n) :
    nabla ((⇑nabla)^[i] ω) = matAct (companion α) (fun j : Fin n => (⇑nabla)^[j] ω) i := by
  have hit : nabla ((⇑nabla)^[(i : ℕ)] ω) = (⇑nabla)^[(i : ℕ) + 1] ω :=
    (Function.iterate_succ_apply' _ _ _).symm
  rw [hit]
  simp only [matAct, companion]
  by_cases h : (i : ℕ) + 1 < n
  · simp only [h, if_true, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro hj'
      exact hj (Fin.ext hj')
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · have hi : (i : ℕ) + 1 = n := by have := i.isLt; omega
    simp only [h, if_false, _root_.neg_smul, Finset.sum_neg_distrib]
    rw [hi, hlast]

theorem exists_companion_coeffs_of_cyclic_basis {n : ℕ} (nabla : MM →+ MM) (ω : MM) (b : Module.Basis (Fin n) KK MM)
    (hb : ∀ j, b j = (⇑nabla)^[j] ω) :
    ∃ α : Fin n → KK, (⇑nabla)^[n] ω = -∑ q : Fin n, α q • (⇑nabla)^[q] ω := by
  refine ⟨fun q => -(b.repr ((⇑nabla)^[n] ω) q), ?_⟩
  conv_lhs => rw [← b.sum_repr ((⇑nabla)^[n] ω)]
  simp [hb, _root_.neg_smul, Finset.sum_neg_distrib]

theorem le_minEntryVal_companion {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {n : ℕ} (α : Fin n → Ω)
    (c : ℝ) (hc : c ≤ 0) (hα : ∀ q, (c : EReal) ≤ addVal (α q)) : (c : EReal) ≤ minEntryVal (companion α) := by
  refine le_minEntryVal_iff.2 fun i j => ?_
  simp only [companion]
  split_ifs
  · rw [nu_one]; exact_mod_cast hc
  · simp [nu_zero_eq_top]
  · rw [nu_neg_eq_nu]; exact hα j

end Companion

section LD
variable {k E KK : Type*} [Field k] [Field E] [Field KK] [Algebra k E] [Algebra E KK] [Algebra k KK]
  [IsScalarTower k E KK]

abbrev DerivationDual (k E KK : Type*) [Field k] [Field E] [Field KK] [Algebra k E] [Algebra E KK]
    [Algebra k KK] [IsScalarTower k E KK] := Module.Dual KK (Derivation k E KK)

def dform (h : E) : DerivationDual k E KK where
  toFun θ := θ h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem dform_apply (h : E) (θ : Derivation k E KK) : dform h θ = θ h := rfl

def ExtendsDerivation (D : Derivation k E E) (Dhat : Derivation k KK KK) : Prop :=
  ∀ h : E, Dhat (algebraMap E KK h) = algebraMap E KK (D h)

variable {D : Derivation k E E} {Dhat : Derivation k KK KK}

def derivationBracket (hext : ExtendsDerivation D Dhat) (θ : Derivation k E KK) : Derivation k E KK :=
  Derivation.mk'
    { toFun := fun h => Dhat (θ h) - θ (D h)
      map_add' := fun a b => by simp only [_root_.map_add]; abel
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, smul_sub]
        rw [θ.map_smul, D.map_smul, Dhat.map_smul, θ.map_smul] }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, _root_.map_add, smul_eq_mul]
      simp only [Algebra.smul_def]
      simp only [Derivation.leibniz, smul_eq_mul]
      rw [hext a, hext b]
      ring)

theorem derivationBracket_apply (hext : ExtendsDerivation D Dhat) (θ : Derivation k E KK) (h : E) :
    derivationBracket hext θ h = Dhat (θ h) - θ (D h) := rfl

theorem derivationBracket_smul (hext : ExtendsDerivation D Dhat) (c : KK) (θ : Derivation k E KK) :
    derivationBracket hext (c • θ) = Dhat c • θ + c • derivationBracket hext θ := by
  ext h
  simp only [derivationBracket_apply, Derivation.smul_apply, Derivation.add_apply, smul_eq_mul, Derivation.leibniz]
  ring

theorem derivationBracket_add (hext : ExtendsDerivation D Dhat) (θ θ' : Derivation k E KK) :
    derivationBracket hext (θ + θ') = derivationBracket hext θ + derivationBracket hext θ' := by
  ext h
  simp only [derivationBracket_apply, Derivation.add_apply, _root_.map_add]
  ring

def lieDeriv (hext : ExtendsDerivation D Dhat) (ω : DerivationDual k E KK) : DerivationDual k E KK where
  toFun θ := Dhat (ω θ) - ω (derivationBracket hext θ)
  map_add' θ θ' := by simp only [_root_.map_add, derivationBracket_add]; abel
  map_smul' c θ := by
    simp only [_root_.map_smul, derivationBracket_smul, _root_.map_add, smul_eq_mul, RingHom.id_apply, Derivation.leibniz]
    ring

theorem lieDeriv_apply (hext : ExtendsDerivation D Dhat) (ω : DerivationDual k E KK) (θ : Derivation k E KK) :
    lieDeriv hext ω θ = Dhat (ω θ) - ω (derivationBracket hext θ) := rfl

theorem lieDeriv_unique (hext : ExtendsDerivation D Dhat) (ω ω' : DerivationDual k E KK)
    (h : ∀ θ, ω' θ = Dhat (ω θ) - ω (derivationBracket hext θ)) : ω' = lieDeriv hext ω := by
  ext θ
  rw [h, lieDeriv_apply]

theorem lieDeriv_add (hext : ExtendsDerivation D Dhat) (ω ω' : DerivationDual k E KK) :
    lieDeriv hext (ω + ω') = lieDeriv hext ω + lieDeriv hext ω' := by
  ext θ
  simp only [lieDeriv_apply, LinearMap.add_apply, _root_.map_add]
  ring

theorem lieDeriv_smul (hext : ExtendsDerivation D Dhat) (g : KK) (ω : DerivationDual k E KK) :
    lieDeriv hext (g • ω) = Dhat g • ω + g • lieDeriv hext ω := by
  ext θ
  simp only [lieDeriv_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

theorem lieDeriv_dform (hext : ExtendsDerivation D Dhat) (h : E) : lieDeriv hext (dform h) = dform (D h) := by
  ext θ
  simp only [lieDeriv_apply, dform_apply, derivationBracket_apply]
  ring

theorem lieDeriv_smul_dform (hext : ExtendsDerivation D Dhat) (g : KK) (h : E) :
    lieDeriv hext (g • dform h) = Dhat g • dform h + g • dform (D h) := by
  rw [lieDeriv_smul, lieDeriv_dform]

def lieDerivHom (hext : ExtendsDerivation D Dhat) : DerivationDual k E KK →+ DerivationDual k E KK where
  toFun := lieDeriv hext
  map_zero' := by ext θ; simp [lieDeriv_apply]
  map_add' := lieDeriv_add hext

theorem lieDerivHom_isConnection (hext : ExtendsDerivation D Dhat) : IsConnection Dhat (lieDerivHom hext) := fun g ω => lieDeriv_smul hext g ω

end LD

end

end Foliation.Curves.Local.NormalModule
