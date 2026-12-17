import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.IntegralSubstitution
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EtaleFibration
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {R : Type*} [CommRing R] {α β γ : Type*}

lemma finsum_eq_sum_range_of_support_subset {M : Type*} [AddCommMonoid M] {f : β → M} {g : α → β}
    (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) :
    ∑ᶠ i, f i = ∑ᶠ j, f (g j) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

lemma subst_reindex [Finite α] [Finite β] (g : α → β) (hg : Function.Injective g)
    {τ : β → MvPowerSeries γ R} (hτ : ∀ i, constantCoeff (τ i) = 0)
    (F : MvPowerSeries β R) (G : MvPowerSeries α R)
    (hG : ∀ I, coeff I G = coeff (Finsupp.mapDomain g I) F)
    (hF : ∀ K, coeff K F ≠ 0 → ↑K.support ⊆ Set.range g) :
    subst τ F = subst (τ ∘ g) G := by
  classical
  have h1 : HasSubst τ := hasSubst_of_constantCoeff_zero hτ
  have h2 : HasSubst (τ ∘ g) := hasSubst_of_constantCoeff_zero fun i => hτ (g i)
  ext e
  rw [coeff_subst h1, coeff_subst h2]
  have key : ∀ I : α →₀ ℕ, coeff I G • coeff e (I.prod fun s k => (τ ∘ g) s ^ k) =
      coeff (Finsupp.mapDomain g I) F •
        coeff e ((Finsupp.mapDomain g I).prod fun s k => τ s ^ k) := by
    intro I
    rw [hG, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    rfl
  simp_rw [key]
  refine finsum_eq_sum_range_of_support_subset
    (f := fun K => coeff K F • coeff e (K.prod fun s k => τ s ^ k)) (Finsupp.mapDomain_injective hg) ?_
  intro K hK
  have hK' : coeff K F ≠ 0 := fun h0 => hK (by simp [h0])
  exact ⟨_, Finsupp.mapDomain_comapDomain g hg K (hF K hK')⟩

end

section
variable {R : Type*} [CommRing R] {N : ℕ}

lemma order_finprod {α : Type*} [DecidableEq α] {a : α → MvPowerSeries (Fin N) R}
    (ha : ∀ i, constantCoeff (a i) = 0) (d : α →₀ ℕ) (s : Finset α) :
    WeightedBoxes.order (∑ i ∈ s, d i) (∏ i ∈ s, a i ^ d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using WeightedBoxes.order_of_eq_zero (R := R) (n := N) 1
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact ((WeightedBoxes.order_one_of_const (ha x)).pow _).mul ih

lemma coeff_linear_subst {n : ℕ} {a : Fin n → MvPowerSeries (Fin N) R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries (Fin n) R) (b : Fin N) :
    coeff (Finsupp.single b 1) (subst a f) =
      ∑ l, coeff (Finsupp.single l 1) f * coeff (Finsupp.single b 1) (a l) := by
  classical
  rw [coeff_subst (eval_zero ha)]
  have hinj : Function.Injective fun l : Fin n => Finsupp.single l (1 : ℕ) :=
    Finsupp.single_left_injective one_ne_zero
  rw [finsum_eq_sum_range_of_support_subset hinj]
  · rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.prod_single_index (by simp), pow_one, smul_eq_mul]
  · intro d hd
    have hd' : coeff (Finsupp.single b 1) (d.prod fun s e => a s ^ e) ≠ 0 := by
      intro h0; apply hd; show _ • _ = 0; rw [h0, smul_zero]
    have hord := order_finprod ha d Finset.univ
    rw [← Finsupp.degree_eq_sum, ← Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] at hord
    by_cases h0 : d = 0
    · subst h0
      exfalso; apply hd'
      simp [coeff_one, Finsupp.single_ne_zero.2 one_ne_zero]
    have h1 : d.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff d).1 h)
    by_cases h2 : d.degree = 1
    · obtain ⟨l, rfl⟩ := WeightedBoxes.eq_single_of_degree_one d h2
      exact ⟨l, rfl⟩
    · exfalso; apply hd'
      exact hord _ (by rw [Finsupp.degree_single]; omega)

noncomputable def embedding (z : Fin N) (g : PowerSeries R) : MvPowerSeries (Fin N) R :=
  subst (fun _ : Unit => (X z : MvPowerSeries (Fin N) R)) g

lemma embedding_const (z : Fin N) {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) :
    constantCoeff (embedding z g) = 0 := by
  unfold embedding; rw [const_subst_zero (fun _ => constantCoeff_X z)]; exact hg

lemma coeff_embedding_single (z b : Fin N) (g : PowerSeries R) :
    coeff (Finsupp.single b 1) (embedding z g) = if b = z then PowerSeries.coeff 1 g else 0 := by
  classical
  have := PowerSeries.coeff_subst_single (R := R) z g (Finsupp.single b 1)
  unfold embedding
  rw [show (subst (fun _ : Unit => (X z : MvPowerSeries (Fin N) R)) g) =
    PowerSeries.subst (X z : MvPowerSeries (Fin N) R) g from rfl, this]
  by_cases hb : b = z
  · subst hb; simp
  · rw [if_neg hb, if_neg]
    rw [Finsupp.single_apply, if_neg hb, Finsupp.single_zero]
    exact Finsupp.single_ne_zero.2 one_ne_zero

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def initialSection {σ : Type} : Option σ → PowerSeries P := fun o => Option.elim o PowerSeries.X fun _ => 0

lemma evalZero_const {σ : Type} (o : Option σ) : constantCoeff (initialSection (P := P) o) = 0 := by
  cases o
  · exact PowerSeries.constantCoeff_X
  · simp [initialSection]

lemma evalZero_mem_integers {σ : Type} (o : Option σ) : IntegralityCondition (initialSection (P := P) o) := by
  cases o
  · exact isIntegral_X ()
  · intro I; simp [initialSection]

lemma flow_line {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ → MvPowerSeries σ P) (i : σ) (lam : P)
    (φ : σ → MvPowerSeries (Option σ) P) (hφ : IsFlow β i lam φ) :
    (∀ m, IntegralityCondition (subst initialSection (φ m) : PowerSeries P) ∧
      PowerSeries.constantCoeff (subst initialSection (φ m) : PowerSeries P) = 0) ∧
    ∀ m, (subst (fun l => (subst initialSection (φ l) : PowerSeries P)) (β m) : PowerSeries P) =
      PowerSeries.C (constantCoeff (β m)) + if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
  obtain ⟨h1, -, h3⟩ := hφ
  refine ⟨fun m => ⟨subst_mem_integers evalZero_const evalZero_mem_integers (h1 m).1, ?_⟩, fun m => ?_⟩
  · show constantCoeff (subst initialSection (φ m)) = 0
    rw [const_subst_zero evalZero_const]; exact (h1 m).2
  rw [← comp_zero (fun l => (h1 l).2) evalZero_const, h3 m, subst_add evalZero_const, comp_zero (fun l => constantCoeff_X _)
    evalZero_const]
  have e1 : (fun s => subst (initialSection (P := P)) (X (some s) : MvPowerSeries (Option σ) P)) = 0 := by
    funext s; rw [subst_X (eval_zero evalZero_const)]; rfl
  rw [e1, subst_zero]
  congr 1
  split_ifs
  · rw [subst_mul evalZero_const, subst_C, subst_X (eval_zero evalZero_const)]; rfl
  · rw [← coe_substAlgHom (eval_zero evalZero_const), map_zero]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.EtaleFibration
