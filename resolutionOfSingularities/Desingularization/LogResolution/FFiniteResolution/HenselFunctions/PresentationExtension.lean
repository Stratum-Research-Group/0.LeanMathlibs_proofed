import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.RingOperations

noncomputable section

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}

def emptyPresentation : ImplicitPresentation κ I where
  m := 0
  r := 0
  n := fun l => l.elim0
  arg := fun l => l.elim0
  φ := fun l => l.elim0
  G := fun j => j.elim0
  y₀ := fun j => j.elim0
  harg := fun l => l.elim0
  hG := fun j => j.elim0
  hJ := ⟨1, by simp⟩

section
variable {F : Type u} [NormedField F]

theorem isPresentedFunctionWithResidue_apply (a : A) : IsPresentedFunctionWithResidue κ I (fun π : A →+* F => π a) a :=
  ⟨emptyPresentation, C a, by simp, fun π _ y _ => by simp⟩

theorem isPresentedFunctionWithResidue_neg {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue κ I f a) : IsPresentedFunctionWithResidue κ I (fun π => - f π) (-a) := by
  obtain ⟨P, z, hz, hfz⟩ := hf
  refine ⟨P, -z, ?_, fun π hπ y hy => by show -f π = _; rw [hfz π hπ y hy, eval₂_neg]⟩
  have : aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (-z) - -a =
      -(aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z - a) := by rw [map_neg]; ring
  rw [this]; exact I.neg_mem hz

theorem isPresentedFunctionWithResidue_of_sub_mem {f : (A →+* F) → F} {a b : A} (hf : IsPresentedFunctionWithResidue κ I f a) (hab : a - b ∈ I) : IsPresentedFunctionWithResidue κ I f b := by
  obtain ⟨P, z, hz, hfz⟩ := hf
  refine ⟨P, z, ?_, hfz⟩
  have := I.add_mem hz hab
  rwa [sub_add_sub_cancel] at this

theorem isPresentedFunctionWithResidue_congr {f g : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue κ I f a) (hg : ∀ π, IsAdmissible I π → g π = f π) :
    IsPresentedFunctionWithResidue κ I g a := by
  obtain ⟨P, z, hz, hfz⟩ := hf
  exact ⟨P, z, hz, fun π hπ y hy => by rw [hg π hπ, hfz π hπ y hy]⟩
end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_eval₂_le_one_and_norm_sub_lt_one (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) {σ : Type*} (x x' : σ → F)
    (hx : ∀ s, ‖x s‖ ≤ 1) (hx' : ∀ s, ‖x' s‖ ≤ 1) (hd : ∀ s, ‖x s - x' s‖ < 1) (p : MvPolynomial σ A) :
    ‖eval₂ π x p‖ ≤ 1 ∧ ‖eval₂ π x' p‖ ≤ 1 ∧ ‖eval₂ π x p - eval₂ π x' p‖ < 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hπ a]
  | add p q hp hq =>
    simp only [eval₂_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hq.1),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.2.1 hq.2.1), ?_⟩
    have : eval₂ π x p + eval₂ π x q - (eval₂ π x' p + eval₂ π x' q) =
        (eval₂ π x p - eval₂ π x' p) + (eval₂ π x q - eval₂ π x' q) := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hp.2.2 hq.2.2)
  | mul_X p s hp =>
    simp only [eval₂_mul, eval₂_X]
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hp.1 (norm_nonneg _) (hx s),
      by rw [norm_mul]; exact mul_le_one₀ hp.2.1 (norm_nonneg _) (hx' s), ?_⟩
    have : eval₂ π x p * x s - eval₂ π x' p * x' s =
        (eval₂ π x p - eval₂ π x' p) * x s + eval₂ π x' p * (x s - x' s) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hp.2.2 (hx s)
    · rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right hp.2.1 (norm_nonneg _) (hd s)

theorem norm_add_lt_one {u w : F} (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) : ‖u + w‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu hw)

theorem norm_add_le_one {u w : F} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖u + w‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hw)

variable [CompleteSpace F]

theorem norm_seriesValue_le_one_and_sub_lt_one (P : ImplicitPresentation κ I) {π : A →+* F} (hπ : IsAdmissible I π) (y : Fin P.m → F)
    (hy : ∀ a, ‖y a - π (P.y₀ a)‖ < 1) (l : Fin P.r) :
    ‖P.seriesValue π y l‖ ≤ 1 ∧ ‖P.seriesValue π y l - π (algebraMap κ A (P.φ l 0))‖ < 1 := by
  have hya : ∀ i, ‖y (P.arg l i)‖ < 1 := fun i => by
    have h := norm_add_lt_one (hy (P.arg l i)) (hπ.2 _ (P.harg l i))
    rwa [sub_add_cancel] at h
  set c : ℝ := ((Finset.univ.sup fun i => ‖y (P.arg l i)‖₊ : NNReal) : ℝ) with hc_def
  have hc0 : 0 ≤ c := NNReal.coe_nonneg _
  have hc1 : c < 1 := by
    rw [hc_def, ← NNReal.coe_one, NNReal.coe_lt_coe]
    exact (Finset.sup_lt_iff (by simp)).mpr fun i _ => by
      rw [← NNReal.coe_lt_coe]; simpa using hya i
  have hle : ∀ i, ‖y (P.arg l i)‖ ≤ c := fun i => by
    rw [hc_def, ← coe_nnnorm, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun i => ‖y (P.arg l i)‖₊) (Finset.mem_univ i)
  set t : (Fin (P.n l) →₀ ℕ) → F := fun d =>
    π (algebraMap κ A (P.φ l d)) * ∏ i, y (P.arg l i) ^ d i with ht
  have htb : ∀ d, ‖t d‖ ≤ c ^ d.degree := fun d => by
    simp only [ht, norm_mul, norm_prod, norm_pow]
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact (mul_le_of_le_one_left (by positivity) (hπ.1 _)).trans (Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hle i) _))
  have hsum : Summable t := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    apply squeeze_zero_norm htb
    have hdeg : Filter.Tendsto (fun d : Fin (P.n l) →₀ ℕ => d.degree) Filter.cofinite Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro N
      have := (Finsupp.finite_of_degree_lt (σ := Fin (P.n l)) N).eventually_cofinite_notMem
      filter_upwards [this] with d hd
      simpa using hd
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp hdeg
  have hsplit := hsum.tsum_eq_add_tsum_ite 0
  have ht0 : t 0 = π (algebraMap κ A (P.φ l 0)) := by simp [ht]
  have hrest : ‖∑' d, if d = 0 then 0 else t d‖ ≤ c := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hc0 fun d => ?_
    split_ifs with h
    · simpa using hc0
    · refine (htb d).trans (pow_le_of_le_one hc0 hc1.le ?_)
      rwa [ne_eq, Finsupp.degree_eq_zero_iff]
  have hphi : P.seriesValue π y l = t 0 + ∑' d, if d = 0 then 0 else t d := hsplit
  refine ⟨?_, ?_⟩
  · rw [hphi, ht0]; exact norm_add_le_one (hπ.1 _) (hrest.trans hc1.le)
  · rw [hphi, ht0, add_sub_cancel_left]; exact hrest.trans_lt hc1

theorem norm_sub_lt_one_and_norm_le_one (hS : ∀ (P : ImplicitPresentation κ I) (π : A →+* F), IsAdmissible I π → ∃ y, P.IsSolutionAt π y) {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue κ I f a)
    (π : A →+* F) (hπ : IsAdmissible I π) : ‖f π - π a‖ < 1 ∧ ‖f π‖ ≤ 1 := by
  obtain ⟨P, z, hz, hfz⟩ := hf
  obtain ⟨y, hy⟩ := hS P π hπ
  rw [hfz π hπ y hy]
  have hx : ∀ s, ‖Sum.elim y (P.seriesValue π y) s‖ ≤ 1 ∧
      ‖Sum.elim (fun a => π (P.y₀ a)) (fun l => π (algebraMap κ A (P.φ l 0))) s‖ ≤ 1 ∧
      ‖Sum.elim y (P.seriesValue π y) s -
        Sum.elim (fun a => π (P.y₀ a)) (fun l => π (algebraMap κ A (P.φ l 0))) s‖ < 1 := by
    rintro (a | l)
    · simp only [Sum.elim_inl]
      refine ⟨?_, hπ.1 _, hy.2 a⟩
      have h := norm_add_le_one (hy.2 a).le (hπ.1 (P.y₀ a))
      rwa [sub_add_cancel] at h
    · simp only [Sum.elim_inr]
      have := norm_seriesValue_le_one_and_sub_lt_one P hπ y hy.2 l
      exact ⟨this.1, hπ.1 _, this.2⟩
  obtain ⟨h1, -, h3⟩ := norm_eval₂_le_one_and_norm_sub_lt_one π hπ.1 _ _ (fun s => (hx s).1) (fun s => (hx s).2.1)
    (fun s => (hx s).2.2) z
  have hx'z : eval₂ π (Sum.elim (fun a => π (P.y₀ a)) (fun l => π (algebraMap κ A (P.φ l 0)))) z =
      π (aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z) := by
    rw [aeval_def, eval₂_comp_left, Algebra.algebraMap_self, RingHom.comp_id, Sum.comp_elim]
    rfl
  refine ⟨?_, h1⟩
  have : eval₂ π (Sum.elim y (P.seriesValue π y)) z - π a =
      (eval₂ π (Sum.elim y (P.seriesValue π y)) z -
        eval₂ π (Sum.elim (fun a => π (P.y₀ a)) (fun l => π (algebraMap κ A (P.φ l 0)))) z) +
      π (aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z - a) := by
    rw [map_sub, hx'z]; ring
  rw [this]; exact norm_add_lt_one h3 (hπ.2 _ hz)
end

structure PresentationExtension (P : ImplicitPresentation κ I) where
  m₂ : ℕ
  r₂ : ℕ
  n₂ : Fin r₂ → ℕ
  arg₂ : ∀ l, Fin (n₂ l) → Fin P.m ⊕ Fin m₂
  φ₂ : ∀ l, MvPowerSeries (Fin (n₂ l)) κ
  H : Fin m₂ → MvPolynomial ((Fin P.m ⊕ Fin m₂) ⊕ (Fin P.r ⊕ Fin r₂)) A
  w₀ : Fin m₂ → A

namespace PresentationExtension
variable {P : ImplicitPresentation κ I} (E : PresentationExtension P)

def aritySum : Fin P.r ⊕ Fin E.r₂ → ℕ := Sum.elim P.n E.n₂

def argSum : ∀ s, Fin (E.aritySum s) → Fin P.m ⊕ Fin E.m₂ := fun s =>
  Sum.rec (motive := fun s => Fin (E.aritySum s) → Fin P.m ⊕ Fin E.m₂) (fun l i => Sum.inl (P.arg l i)) E.arg₂ s

def seriesSum : ∀ s, MvPowerSeries (Fin (E.aritySum s)) κ := fun s =>
  Sum.rec (motive := fun s => MvPowerSeries (Fin (E.aritySum s)) κ) P.φ E.φ₂ s

def residuePoint : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂) → A :=
  Sum.elim (Sum.elim P.y₀ E.w₀) fun s => algebraMap κ A (E.seriesSum s 0)

def linearCoeff (s : Fin P.r ⊕ Fin E.r₂) (b : Fin P.m ⊕ Fin E.m₂) : A :=
  ∑ i : Fin (E.aritySum s), if E.argSum s i = b then algebraMap κ A (E.seriesSum s (Finsupp.single i 1)) else 0

def residualDerivative (p : MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A) (b : Fin P.m ⊕ Fin E.m₂) : A :=
  aeval E.residuePoint (pderiv (Sum.inl b) p) + ∑ s, aeval E.residuePoint (pderiv (Sum.inr s) p) * E.linearCoeff s b

def equations : Fin P.m ⊕ Fin E.m₂ → MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A :=
  Sum.elim (fun j => rename (Sum.map Sum.inl Sum.inl) (P.G j)) E.H

abbrev unknownsEquiv : Fin P.m ⊕ Fin E.m₂ ≃ Fin (P.m + E.m₂) := finSumFinEquiv
abbrev placeholdersEquiv : Fin P.r ⊕ Fin E.r₂ ≃ Fin (P.r + E.r₂) := finSumFinEquiv

def variablesToFin : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂) → Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂) :=
  Sum.map E.unknownsEquiv E.placeholdersEquiv

theorem variablesToFin_injective : Function.Injective E.variablesToFin := Sum.map_injective.mpr ⟨E.unknownsEquiv.injective, E.placeholdersEquiv.injective⟩

def arityFin (l : Fin (P.r + E.r₂)) : ℕ := E.aritySum (E.placeholdersEquiv.symm l)
def argFin (l : Fin (P.r + E.r₂)) (i : Fin (E.arityFin l)) : Fin (P.m + E.m₂) := E.unknownsEquiv (E.argSum (E.placeholdersEquiv.symm l) i)
def seriesFin (l : Fin (P.r + E.r₂)) : MvPowerSeries (Fin (E.arityFin l)) κ := E.seriesSum (E.placeholdersEquiv.symm l)
def equationsFin (j : Fin (P.m + E.m₂)) : MvPolynomial (Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂)) A :=
  rename E.variablesToFin (E.equations (E.unknownsEquiv.symm j))
def initialFin (j : Fin (P.m + E.m₂)) : A := Sum.elim P.y₀ E.w₀ (E.unknownsEquiv.symm j)

theorem initialFin_comp_variablesToFin : (Sum.elim E.initialFin fun l => algebraMap κ A (E.seriesFin l 0)) ∘ E.variablesToFin = E.residuePoint := by
  funext x
  rcases x with x | s
  · simp [variablesToFin, initialFin, residuePoint]
  · show algebraMap κ A (E.seriesSum (E.placeholdersEquiv.symm (E.placeholdersEquiv s)) 0) = _
    rw [Equiv.symm_apply_apply]; rfl

theorem residuePoint_comp_inl : E.residuePoint ∘ Sum.map Sum.inl Sum.inl = Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) := by
  funext x; rcases x with x | s <;> rfl

theorem pderiv_rename_of_forall_ne {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] (f : σ → τ) (v : τ) (hv : ∀ x, f x ≠ v) (p : MvPolynomial σ A) :
    pderiv v (rename f p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (vars_rename f p h)
  exact hv x hx

theorem linearCoeff_inl_inl (l : Fin P.r) (a : Fin P.m) : E.linearCoeff (Sum.inl l) (Sum.inl a) =
    ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0 := by
  unfold linearCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if (Sum.inl (P.arg l i) : Fin P.m ⊕ Fin E.m₂) = Sum.inl a then _ else _) = _
  simp only [Sum.inl.injEq]; rfl

theorem linearCoeff_inl_inr (l : Fin P.r) (a : Fin E.m₂) : E.linearCoeff (Sum.inl l) (Sum.inr a) = 0 := by
  simp only [linearCoeff]
  exact Finset.sum_eq_zero fun i _ => if_neg (by simp [argSum])

theorem residualDerivative_rename_inl_apply_inl (p : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (a : Fin P.m) :
    E.residualDerivative (rename (Sum.map Sum.inl Sum.inl) p) (Sum.inl a) =
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inl a) p) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inr l) p) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0 := by
  have hinj : Function.Injective
      (Sum.map Sum.inl Sum.inl : Fin P.m ⊕ Fin P.r → (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) :=
    Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩
  simp only [residualDerivative, Fintype.sum_sum_type]
  rw [show (Sum.inl (Sum.inl a) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) =
    Sum.map Sum.inl Sum.inl (Sum.inl a) from rfl, pderiv_rename hinj, aeval_rename, residuePoint_comp_inl]
  have h2 : ∀ l : Fin E.r₂, pderiv (Sum.inr (Sum.inr l) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) (rename (Sum.map Sum.inl Sum.inl) p) = 0 :=
    fun l => pderiv_rename_of_forall_ne _ _ (by rintro (x | x) <;> simp) p
  simp only [h2, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (Sum.inr (Sum.inl l) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) =
    Sum.map Sum.inl Sum.inl (Sum.inr l) from rfl, pderiv_rename hinj, aeval_rename, residuePoint_comp_inl, linearCoeff_inl_inl]

theorem residualDerivative_rename_inl_apply_inr (p : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (a : Fin E.m₂) :
    E.residualDerivative (rename (Sum.map Sum.inl Sum.inl) p) (Sum.inr a) = 0 := by
  simp only [residualDerivative, Fintype.sum_sum_type]
  rw [pderiv_rename_of_forall_ne _ _ (by rintro (x | x) <;> simp) p]
  have h2 : ∀ l : Fin E.r₂, pderiv (Sum.inr (Sum.inr l) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) (rename (Sum.map Sum.inl Sum.inl) p) = 0 :=
    fun l => pderiv_rename_of_forall_ne _ _ (by rintro (x | x) <;> simp) p
  simp [h2, linearCoeff_inl_inr]

end PresentationExtension

namespace PresentationExtension
variable {P : ImplicitPresentation κ I} (E : PresentationExtension P)

theorem sum_argFin_eq_linearCoeff (l : Fin (P.r + E.r₂)) (b : Fin P.m ⊕ Fin E.m₂) :
    (∑ i : Fin (E.arityFin l), if E.argFin l i = E.unknownsEquiv b then algebraMap κ A (E.seriesFin l (Finsupp.single i 1)) else 0) =
      E.linearCoeff (E.placeholdersEquiv.symm l) b := by
  unfold linearCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [argFin, EmbeddingLike.apply_eq_iff_eq]; rfl

theorem jacobianFin_entry_eq_residualDerivative (x b : Fin P.m ⊕ Fin E.m₂) :
    aeval (Sum.elim E.initialFin fun l => algebraMap κ A (E.seriesFin l 0)) (pderiv (Sum.inl (E.unknownsEquiv b)) (E.equationsFin (E.unknownsEquiv x))) +
      ∑ l : Fin (P.r + E.r₂), aeval (Sum.elim E.initialFin fun l => algebraMap κ A (E.seriesFin l 0))
        (pderiv (Sum.inr l) (E.equationsFin (E.unknownsEquiv x))) *
        ∑ i : Fin (E.arityFin l), (if E.argFin l i = E.unknownsEquiv b then algebraMap κ A (E.seriesFin l (Finsupp.single i 1)) else 0) =
    E.residualDerivative (E.equations x) b := by
  simp only [equationsFin, Equiv.symm_apply_apply]
  rw [show (Sum.inl (E.unknownsEquiv b) : Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂)) = E.variablesToFin (Sum.inl b) from rfl,
    pderiv_rename E.variablesToFin_injective, aeval_rename, initialFin_comp_variablesToFin]
  unfold residualDerivative
  congr 1
  refine (Fintype.sum_equiv E.placeholdersEquiv _ _ (fun s => ?_)).symm
  rw [show (Sum.inr (E.placeholdersEquiv s) : Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂)) = E.variablesToFin (Sum.inr s) from rfl,
    pderiv_rename E.variablesToFin_injective, aeval_rename, initialFin_comp_variablesToFin, sum_argFin_eq_linearCoeff, Equiv.symm_apply_apply]

theorem det_jacobianFin_eq_mul_det : (Matrix.of fun (j a : Fin (P.m + E.m₂)) =>
    aeval (Sum.elim E.initialFin fun l => algebraMap κ A (E.seriesFin l 0)) (pderiv (Sum.inl a) (E.equationsFin j)) +
      ∑ l : Fin (P.r + E.r₂), aeval (Sum.elim E.initialFin fun l => algebraMap κ A (E.seriesFin l 0))
        (pderiv (Sum.inr l) (E.equationsFin j)) *
        ∑ i : Fin (E.arityFin l), if E.argFin l i = a then algebraMap κ A (E.seriesFin l (Finsupp.single i 1)) else 0).det =
    (Matrix.of fun (j a : Fin P.m) =>
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0).det *
    (Matrix.of fun (j a : Fin E.m₂) => E.residualDerivative (E.H j) (Sum.inr a)).det := by
  trans (Matrix.of fun x b => E.residualDerivative (E.equations x) b).det
  · rw [← Matrix.det_reindex_self E.unknownsEquiv.symm]
    congr 1
    ext x b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.of_apply]
    exact E.jacobianFin_entry_eq_residualDerivative x b
  · set N := Matrix.of fun x b => E.residualDerivative (E.equations x) b with hN
    have h12 : N.toBlocks₁₂ = 0 := by ext j a; exact E.residualDerivative_rename_inl_apply_inr (P.G j) a
    rw [← Matrix.fromBlocks_toBlocks N, h12, Matrix.det_fromBlocks_zero₁₂]
    congr 1
    congr 1
    ext j a; exact E.residualDerivative_rename_inl_apply_inl (P.G j) a

theorem argSum_mem (harg₂ : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I) :
    ∀ s i, Sum.elim P.y₀ E.w₀ (E.argSum s i) ∈ I := by
  rintro (l | l) i
  · exact P.harg l i
  · exact harg₂ l i

def toPresentation (harg₂ : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I) (hG₂ : ∀ j, aeval E.residuePoint (E.H j) ∈ I)
    (hJ₂ : ∃ u, u * (Matrix.of fun j a : Fin E.m₂ => E.residualDerivative (E.H j) (Sum.inr a)).det - 1 ∈ I) : ImplicitPresentation κ I where
  m := P.m + E.m₂
  r := P.r + E.r₂
  n := E.arityFin
  arg := E.argFin
  φ := E.seriesFin
  G := E.equationsFin
  y₀ := E.initialFin
  harg l i := by
    show Sum.elim P.y₀ E.w₀ (E.unknownsEquiv.symm (E.unknownsEquiv (E.argSum (E.placeholdersEquiv.symm l) i))) ∈ I
    rw [Equiv.symm_apply_apply]
    exact E.argSum_mem harg₂ _ i
  hG j := by
    show aeval (Sum.elim E.initialFin fun l => algebraMap κ A (E.seriesFin l 0)) (rename E.variablesToFin (E.equations (E.unknownsEquiv.symm j))) ∈ I
    rw [aeval_rename, initialFin_comp_variablesToFin]
    generalize E.unknownsEquiv.symm j = x
    rcases x with j | j
    · show aeval E.residuePoint (rename (Sum.map Sum.inl Sum.inl) (P.G j)) ∈ I
      rw [aeval_rename, residuePoint_comp_inl]; exact P.hG j
    · exact hG₂ j
  hJ := by
    obtain ⟨u, hu⟩ := P.hJ
    obtain ⟨u₂, hu₂⟩ := hJ₂
    refine ⟨u * u₂, ?_⟩
    rw [E.det_jacobianFin_eq_mul_det]
    have h := add_mem (I.mul_mem_right (u₂ * (Matrix.of fun j a : Fin E.m₂ => E.residualDerivative (E.H j) (Sum.inr a)).det) hu) hu₂
    convert h using 1
    ring
end PresentationExtension

namespace PresentationExtension
variable {P : ImplicitPresentation κ I} (E : PresentationExtension P) {F : Type u} [NormedField F]

def seriesValue (π : A →+* F) (yS : Fin P.m ⊕ Fin E.m₂ → F) (s : Fin P.r ⊕ Fin E.r₂) : F :=
  ∑' d : Fin (E.aritySum s) →₀ ℕ, π (algebraMap κ A (E.seriesSum s d)) * ∏ i, yS (E.argSum s i) ^ d i

def pointWithPlaceholders (π : A →+* F) (yS : Fin P.m ⊕ Fin E.m₂ → F) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂) → F :=
  Sum.elim yS (E.seriesValue π yS)

variable {harg₂ : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I} {hG₂ : ∀ j, aeval E.residuePoint (E.H j) ∈ I}
  {hJ₂ : ∃ u, u * (Matrix.of fun j a : Fin E.m₂ => E.residualDerivative (E.H j) (Sum.inr a)).det - 1 ∈ I}

theorem seriesValue_comp_variablesToFin (π : A →+* F) (Y : Fin (P.m + E.m₂) → F) :
    Sum.elim Y ((E.toPresentation harg₂ hG₂ hJ₂).seriesValue π Y) ∘ E.variablesToFin = E.pointWithPlaceholders π (Y ∘ E.unknownsEquiv) := by
  funext x
  rcases x with x | s
  · rfl
  · show E.seriesValue π (Y ∘ E.unknownsEquiv) (E.placeholdersEquiv.symm (E.placeholdersEquiv s)) = _
    rw [Equiv.symm_apply_apply]; rfl

theorem eval₂_rename_variablesToFin (π : A →+* F) (Y : Fin (P.m + E.m₂) → F)
    (p : MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A) :
    eval₂ π (Sum.elim Y ((E.toPresentation harg₂ hG₂ hJ₂).seriesValue π Y)) (rename E.variablesToFin p) = eval₂ π (E.pointWithPlaceholders π (Y ∘ E.unknownsEquiv)) p := by
  exact (eval₂_rename π E.variablesToFin _ p).trans (congrArg (fun g => eval₂ π g p) (E.seriesValue_comp_variablesToFin π Y))

theorem aeval_rename_variablesToFin (p : MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A) :
    aeval (Sum.elim (E.toPresentation harg₂ hG₂ hJ₂).y₀ fun l => algebraMap κ A ((E.toPresentation harg₂ hG₂ hJ₂).φ l 0))
      (rename E.variablesToFin p) = aeval E.residuePoint p := by
  exact (aeval_rename E.variablesToFin _ p).trans (congrArg (fun g => aeval g p) E.initialFin_comp_variablesToFin)

theorem eval_equations_and_norm_sub_lt_of_isSolutionAt {π : A →+* F} {Y : Fin (P.m + E.m₂) → F} (h : (E.toPresentation harg₂ hG₂ hJ₂).IsSolutionAt π Y) :
    (∀ x, eval₂ π (E.pointWithPlaceholders π (Y ∘ E.unknownsEquiv)) (E.equations x) = 0) ∧
      ∀ x, ‖Y (E.unknownsEquiv x) - π (Sum.elim P.y₀ E.w₀ x)‖ < 1 := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have := h.1 (E.unknownsEquiv x)
    have e : (E.toPresentation harg₂ hG₂ hJ₂).G (E.unknownsEquiv x) = rename E.variablesToFin (E.equations x) := by
      show rename E.variablesToFin (E.equations (E.unknownsEquiv.symm (E.unknownsEquiv x))) = _
      rw [Equiv.symm_apply_apply]
    rw [e] at this; exact (E.eval₂_rename_variablesToFin π Y _).symm.trans this
  · have := h.2 (E.unknownsEquiv x)
    have e : (E.toPresentation harg₂ hG₂ hJ₂).y₀ (E.unknownsEquiv x) = Sum.elim P.y₀ E.w₀ x := by
      show Sum.elim P.y₀ E.w₀ (E.unknownsEquiv.symm (E.unknownsEquiv x)) = _
      rw [Equiv.symm_apply_apply]
    rw [e] at this; exact this

theorem pointWithPlaceholders_comp_inl (π : A →+* F) (yS : Fin P.m ⊕ Fin E.m₂ → F) :
    E.pointWithPlaceholders π yS ∘ Sum.map Sum.inl Sum.inl = Sum.elim (yS ∘ Sum.inl) (P.seriesValue π (yS ∘ Sum.inl)) := by
  funext x; rcases x with x | s <;> rfl

theorem isSolutionAt_comp_inl_of_isSolutionAt {π : A →+* F} {Y : Fin (P.m + E.m₂) → F} (h : (E.toPresentation harg₂ hG₂ hJ₂).IsSolutionAt π Y) :
    P.IsSolutionAt π (Y ∘ E.unknownsEquiv ∘ Sum.inl) := by
  refine ⟨fun j => ?_, fun a => (E.eval_equations_and_norm_sub_lt_of_isSolutionAt h).2 (Sum.inl a)⟩
  have := (E.eval_equations_and_norm_sub_lt_of_isSolutionAt h).1 (Sum.inl j)
  change eval₂ π (E.pointWithPlaceholders π (Y ∘ E.unknownsEquiv)) (rename (Sum.map Sum.inl Sum.inl) (P.G j)) = 0 at this
  rw [eval₂_rename, pointWithPlaceholders_comp_inl] at this; exact this

theorem eval₂_pointWithPlaceholders_rename_inl (π : A →+* F) (Y : Fin (P.m + E.m₂) → F) (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    eval₂ π (E.pointWithPlaceholders π (Y ∘ E.unknownsEquiv)) (rename (Sum.map Sum.inl Sum.inl) z) =
      eval₂ π (Sum.elim (Y ∘ E.unknownsEquiv ∘ Sum.inl) (P.seriesValue π (Y ∘ E.unknownsEquiv ∘ Sum.inl))) z := by
  rw [eval₂_rename, pointWithPlaceholders_comp_inl]; rfl

theorem aeval_residuePoint_rename_inl (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    aeval E.residuePoint (rename (Sum.map Sum.inl Sum.inl) z) = aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z := by
  rw [aeval_rename, residuePoint_comp_inl]
end PresentationExtension

namespace PresentationExtension

abbrev append (P Q : ImplicitPresentation κ I) : PresentationExtension P where
  m₂ := Q.m
  r₂ := Q.r
  n₂ := Q.n
  arg₂ := fun l i => Sum.inr (Q.arg l i)
  φ₂ := Q.φ
  H := fun j => rename (Sum.map Sum.inr Sum.inr) (Q.G j)
  w₀ := Q.y₀

variable (P Q : ImplicitPresentation κ I)

theorem append_residuePoint_comp_inr : (append P Q).residuePoint ∘ Sum.map Sum.inr Sum.inr = Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0) := by
  funext x; rcases x with x | s <;> rfl

theorem append_extraArg_mem : ∀ l i, Sum.elim P.y₀ (append P Q).w₀ ((append P Q).arg₂ l i) ∈ I := fun l i => Q.harg l i

theorem append_aeval_extraEquation_mem : ∀ j, aeval (append P Q).residuePoint ((append P Q).H j) ∈ I := fun j => by
  show aeval (append P Q).residuePoint (rename (Sum.map Sum.inr Sum.inr) (Q.G j)) ∈ I
  rw [aeval_rename, append_residuePoint_comp_inr]; exact Q.hG j

theorem append_residualDerivative_rename_inr (q : MvPolynomial (Fin Q.m ⊕ Fin Q.r) A) (a : Fin Q.m) :
    (append P Q).residualDerivative (rename (Sum.map Sum.inr Sum.inr) q) (Sum.inr a) =
      aeval (Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0)) (pderiv (Sum.inl a) q) +
        ∑ l : Fin Q.r, aeval (Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0)) (pderiv (Sum.inr l) q) *
          ∑ i : Fin (Q.n l), if Q.arg l i = a then algebraMap κ A (Q.φ l (Finsupp.single i 1)) else 0 := by
  have hinj : Function.Injective (Sum.map Sum.inr Sum.inr :
      Fin Q.m ⊕ Fin Q.r → (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r)) :=
    Sum.map_injective.mpr ⟨Sum.inr_injective, Sum.inr_injective⟩
  simp only [residualDerivative, Fintype.sum_sum_type]
  rw [show (Sum.inl (Sum.inr a) : (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r)) =
    Sum.map Sum.inr Sum.inr (Sum.inl a) from rfl, pderiv_rename hinj, aeval_rename]
  have h1 : ∀ l : Fin P.r, pderiv (Sum.inr (Sum.inl l) : (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r))
      (rename (Sum.map Sum.inr Sum.inr) q) = 0 :=
    fun l => pderiv_rename_of_forall_ne _ _ (by rintro (x | x) <;> simp) q
  simp only [h1, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
  change aeval ((append P Q).residuePoint ∘ Sum.map Sum.inr Sum.inr) _ + _ = _
  rw [append_residuePoint_comp_inr]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (Sum.inr (Sum.inr l) : (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r)) =
    Sum.map Sum.inr Sum.inr (Sum.inr l) from rfl, pderiv_rename hinj, aeval_rename, append_residuePoint_comp_inr]
  congr 1
  unfold linearCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if (Sum.inr (Q.arg l i) : Fin P.m ⊕ Fin Q.m) = Sum.inr a then _ else _) = _
  simp only [Sum.inr.injEq]; rfl

theorem append_exists_mul_det_sub_one_mem : ∃ u, u * (Matrix.of fun j a : Fin (append P Q).m₂ =>
    (append P Q).residualDerivative ((append P Q).H j) (Sum.inr a)).det - 1 ∈ I := by
  obtain ⟨u, hu⟩ := Q.hJ
  refine ⟨u, ?_⟩
  convert hu using 3
  exact congrArg Matrix.det (Matrix.ext fun j a => append_residualDerivative_rename_inr P Q (Q.G j) a)

theorem append_pointWithPlaceholders_comp_inr {F : Type u} [NormedField F] (π : A →+* F) (yS : Fin P.m ⊕ Fin Q.m → F) :
    (append P Q).pointWithPlaceholders π yS ∘ Sum.map Sum.inr Sum.inr = Sum.elim (yS ∘ Sum.inr) (Q.seriesValue π (yS ∘ Sum.inr)) := by
  funext x; rcases x with x | s <;> rfl

end PresentationExtension

section
variable {F : Type u} [NormedField F]

theorem exists_implicitPresentation_of_pair {f g : (A →+* F) → F} {a b : A} (hf : IsPresentedFunctionWithResidue κ I f a) (hg : IsPresentedFunctionWithResidue κ I g b) :
    ∃ (P' : ImplicitPresentation κ I) (zf zg : MvPolynomial (Fin P'.m ⊕ Fin P'.r) A),
      aeval (Sum.elim P'.y₀ fun l => algebraMap κ A (P'.φ l 0)) zf - a ∈ I ∧
      aeval (Sum.elim P'.y₀ fun l => algebraMap κ A (P'.φ l 0)) zg - b ∈ I ∧
      ∀ π, IsAdmissible I π → ∀ y, P'.IsSolutionAt π y → f π = eval₂ π (Sum.elim y (P'.seriesValue π y)) zf ∧
        g π = eval₂ π (Sum.elim y (P'.seriesValue π y)) zg := by
  obtain ⟨P, zf, hzf, hf⟩ := hf
  obtain ⟨Q, zg, hzg, hg⟩ := hg
  set E := PresentationExtension.append P Q
  refine ⟨E.toPresentation (PresentationExtension.append_extraArg_mem P Q) (PresentationExtension.append_aeval_extraEquation_mem P Q) (PresentationExtension.append_exists_mul_det_sub_one_mem P Q),
    rename E.variablesToFin (rename (Sum.map Sum.inl Sum.inl) zf), rename E.variablesToFin (rename (Sum.map Sum.inr Sum.inr) zg),
    ?_, ?_, ?_⟩
  · convert hzf using 2
    exact (E.aeval_rename_variablesToFin _).trans (E.aeval_residuePoint_rename_inl zf)
  · convert hzg using 2
    exact (E.aeval_rename_variablesToFin _).trans ((aeval_rename _ _ _).trans (congrArg (fun g => aeval g zg) (PresentationExtension.append_residuePoint_comp_inr P Q)))
  · intro π hπ Y hY
    refine ⟨?_, ?_⟩
    · rw [hf π hπ _ (E.isSolutionAt_comp_inl_of_isSolutionAt hY)]; exact ((E.eval₂_rename_variablesToFin π Y _).trans (E.eval₂_pointWithPlaceholders_rename_inl π Y zf)).symm
    · have hQ : Q.IsSolutionAt π (Y ∘ E.unknownsEquiv ∘ Sum.inr) := by
        refine ⟨fun j => ?_, fun a => (E.eval_equations_and_norm_sub_lt_of_isSolutionAt hY).2 (Sum.inr a)⟩
        have := (E.eval_equations_and_norm_sub_lt_of_isSolutionAt hY).1 (Sum.inr j)
        change eval₂ π (E.pointWithPlaceholders π (Y ∘ E.unknownsEquiv)) (rename (Sum.map Sum.inr Sum.inr) (Q.G j)) = 0 at this
        rw [eval₂_rename, PresentationExtension.append_pointWithPlaceholders_comp_inr] at this; exact this
      rw [hg π hπ _ hQ]
      exact ((E.eval₂_rename_variablesToFin π Y _).trans ((eval₂_rename _ _ _ _).trans
        (congrArg (fun g => eval₂ π g zg) (PresentationExtension.append_pointWithPlaceholders_comp_inr P Q π _)))).symm
end

namespace PresentationExtension

abbrev adjoinInverse (P : ImplicitPresentation κ I) (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (u : A) : PresentationExtension P where
  m₂ := 1
  r₂ := 0
  n₂ := fun l => l.elim0
  arg₂ := fun l => l.elim0
  φ₂ := fun l => l.elim0
  H := fun _ => X (Sum.inl (Sum.inr 0)) * rename (Sum.map Sum.inl Sum.inl) z - 1
  w₀ := fun _ => u

variable (P : ImplicitPresentation κ I) (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (u : A)

theorem adjoinInverse_extraArg_mem : ∀ l i, Sum.elim P.y₀ (adjoinInverse P z u).w₀ ((adjoinInverse P z u).arg₂ l i) ∈ I := fun l => l.elim0

theorem adjoinInverse_aeval_extraEquation (j : Fin 1) : aeval (adjoinInverse P z u).residuePoint ((adjoinInverse P z u).H j) =
    u * aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z - 1 := by
  show aeval (adjoinInverse P z u).residuePoint (X (Sum.inl (Sum.inr 0)) * rename (Sum.map Sum.inl Sum.inl) z - 1) = _
  rw [map_sub, map_mul, aeval_X, map_one, aeval_residuePoint_rename_inl]; rfl

theorem adjoinInverse_residualDerivative (j : Fin 1) : (adjoinInverse P z u).residualDerivative ((adjoinInverse P z u).H j) (Sum.inr 0) =
    aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z := by
  unfold residualDerivative
  have hs : ∀ s, (adjoinInverse P z u).linearCoeff s (Sum.inr 0) = 0 := by
    rintro (l | l)
    · exact (adjoinInverse P z u).linearCoeff_inl_inr l 0
    · exact l.elim0
  simp only [hs, mul_zero, Finset.sum_const_zero, add_zero]
  show aeval _ (pderiv _ (X (Sum.inl (Sum.inr 0)) * rename (Sum.map Sum.inl Sum.inl) z - 1)) = _
  rw [map_sub, pderiv_mul, pderiv_X_self,
    pderiv_rename_of_forall_ne _ (Sum.inl (Sum.inr 0)) (by rintro (x | x) <;> simp) z,
    Derivation.map_one_eq_zero, one_mul, mul_zero, add_zero, sub_zero, aeval_residuePoint_rename_inl]

theorem adjoinInverse_exists_mul_det_sub_one_mem (key : u * aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z - 1 ∈ I) :
    ∃ u', u' * (Matrix.of fun j a : Fin (adjoinInverse P z u).m₂ =>
      (adjoinInverse P z u).residualDerivative ((adjoinInverse P z u).H j) (Sum.inr a)).det - 1 ∈ I := by
  refine ⟨u, ?_⟩
  rw [Matrix.det_unique]
  show u * (adjoinInverse P z u).residualDerivative ((adjoinInverse P z u).H 0) (Sum.inr 0) - 1 ∈ I
  rw [adjoinInverse_residualDerivative]; exact key

end PresentationExtension

theorem isPresentedFunctionWithResidue_inv {F : Type u} [NormedField F] {f : (A →+* F) → F} {a u : A} (hf : IsPresentedFunctionWithResidue κ I f a)
    (hu : u * a - 1 ∈ I) : IsPresentedFunctionWithResidue κ I (fun π => (f π)⁻¹) u := by
  obtain ⟨P, z, hz, hfz⟩ := hf
  have key : u * aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z - 1 ∈ I := by
    have := add_mem (I.mul_mem_left u hz) hu
    convert this using 1; ring
  set E := PresentationExtension.adjoinInverse P z u
  refine ⟨E.toPresentation (PresentationExtension.adjoinInverse_extraArg_mem P z u) (fun j => by rw [PresentationExtension.adjoinInverse_aeval_extraEquation]; exact key) (PresentationExtension.adjoinInverse_exists_mul_det_sub_one_mem P z u key),
    rename E.variablesToFin (X (Sum.inl (Sum.inr 0))), ?_, ?_⟩
  · convert I.zero_mem using 1
    rw [sub_eq_zero]; exact (E.aeval_rename_variablesToFin _).trans (aeval_X _ _)
  · intro π hπ Y hY
    have h1 := hfz π hπ _ (E.isSolutionAt_comp_inl_of_isSolutionAt hY)
    have h2 := (E.eval_equations_and_norm_sub_lt_of_isSolutionAt hY).1 (Sum.inr 0)
    change eval₂ π (E.pointWithPlaceholders π (Y ∘ E.unknownsEquiv))
      (X (Sum.inl (Sum.inr 0)) * rename (Sum.map Sum.inl Sum.inl) z - 1) = 0 at h2
    rw [eval₂_sub, eval₂_mul, eval₂_X, eval₂_one] at h2
    have h3 : E.pointWithPlaceholders π (Y ∘ E.unknownsEquiv) (Sum.inl (Sum.inr 0)) * f π = 1 := by
      rw [h1]
      exact (congrArg (E.pointWithPlaceholders π (Y ∘ E.unknownsEquiv) (Sum.inl (Sum.inr 0)) * ·) (E.eval₂_pointWithPlaceholders_rename_inl π Y z)).symm.trans
        (sub_eq_zero.mp h2)
    show (f π)⁻¹ = _
    rw [inv_eq_of_mul_eq_one_left h3]
    exact ((E.eval₂_rename_variablesToFin π Y _).trans (eval₂_X _ _ _)).symm

theorem closedUnderRingOperations_of_exists_isSolutionAt {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (hS : ∀ (P : ImplicitPresentation κ I) (π : A →+* F), IsAdmissible I π → ∃ y, P.IsSolutionAt π y) : ClosedUnderRingOperations κ I (F := F) := by
  refine ⟨fun a => isPresentedFunctionWithResidue_apply a, fun f g a b hf hg => ⟨?_, ?_, isPresentedFunctionWithResidue_neg hf⟩, fun f a b hf hab => isPresentedFunctionWithResidue_of_sub_mem hf hab,
    fun f g a hf hg => isPresentedFunctionWithResidue_congr hf hg, fun f a hf π hπ => norm_sub_lt_one_and_norm_le_one hS hf π hπ, fun f a u hf hu => isPresentedFunctionWithResidue_inv hf hu⟩
  · obtain ⟨P', zf, zg, h1, h2, h3⟩ := exists_implicitPresentation_of_pair hf hg
    refine ⟨P', zf + zg, ?_, fun π hπ y hy => ?_⟩
    · rw [map_add]; convert I.add_mem h1 h2 using 1; ring
    · show f π + g π = _; rw [(h3 π hπ y hy).1, (h3 π hπ y hy).2, eval₂_add]
  · obtain ⟨P', zf, zg, h1, h2, h3⟩ := exists_implicitPresentation_of_pair hf hg
    refine ⟨P', zf * zg, ?_, fun π hπ y hy => ?_⟩
    · rw [map_mul]
      convert I.add_mem (I.mul_mem_right (aeval (Sum.elim P'.y₀ fun l => algebraMap κ A (P'.φ l 0)) zg) h1)
        (I.mul_mem_left a h2) using 1
      ring
    · show f π * g π = _; rw [(h3 π hπ y hy).1, (h3 π hπ y hy).2, eval₂_mul]

theorem closedUnderRingOperations_of_existsUniqueSolution {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (hS : ExistsUniqueSolution κ I (F := F)) : ClosedUnderRingOperations κ I (F := F) :=
  closedUnderRingOperations_of_exists_isSolutionAt fun P π hπ => (hS P π hπ).exists

end

theorem forall_closedUnderRingOperations_of_existsUnique (κ : Type u) [Field κ]
    (hS : ForallCompleteAlgClosed κ (fun _ _ _ F _ I => ExistsUniqueSolution κ I (F := F))) :
    ForallCompleteAlgClosed κ (fun _ _ _ F _ I => ClosedUnderRingOperations κ I (F := F)) := by
  intro A _ _ F _ _ _ _ I
  exact closedUnderRingOperations_of_existsUniqueSolution (hS A F I)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.RingOperations
