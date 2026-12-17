import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs

universe u
namespace Desingularization.SemistableReduction.LevelSubrings.LogMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {r c d : ℕ}

noncomputable def logMonomial (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (t : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)) : K :=
  laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n

theorem logMonomial_zero (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : logMonomial e y W 0 = 1 := by
  simp [logMonomial, laurentMonomial]

theorem logMonomial_add (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (t t' : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)) :
    logMonomial e y W (t + t') = logMonomial e y W t * logMonomial e y W t' := by
  have h1 : laurentMonomial e (t + t').1 = laurentMonomial e t.1 * laurentMonomial e t'.1 := by
    simp [laurentMonomial, zpow_add, Finset.prod_mul_distrib]
  have h2 : ((t + t').2.prod fun i n => Sum.elim y W i ^ n) =
      (t.2.prod fun i n => Sum.elim y W i ^ n) * (t'.2.prod fun i n => Sum.elim y W i ^ n) := by
    rw [Prod.snd_add]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  unfold logMonomial
  rw [h1, h2]; ring

theorem monomialTerm_eq_smul_logMonomial (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (q : k × (Fin r → ℤ)) :
    monomialTerm e q = q.1 • logMonomial e y W (q.2, 0) := by
  simp [logMonomial, laurentMonomial, monomialTerm, Algebra.smul_def]

theorem logMonomial_single (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (j : Fin c ⊕ Fin d) :
    logMonomial e y W (0, Finsupp.single j 1) = Sum.elim y W j := by
  simp [logMonomial, laurentMonomial]

theorem adjoin_le_span_logMonomial (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (T : AddSubmonoid ((Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)))
    (G : Set K) (hG : ∀ x ∈ G, x ∈ Submodule.span k (logMonomial e y W '' T)) :
    ∀ x ∈ Algebra.adjoin vk.integer G, x ∈ Submodule.span k (logMonomial e y W '' T) := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap a =>
    have : algebraMap vk.integer K a = (a : k) • logMonomial e y W 0 := by
      rw [logMonomial_zero, Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, T.zero_mem, rfl⟩)
  | add x x' _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x x' _ _ hx hy =>
    have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨t, ht, rfl⟩, _, ⟨t', ht', rfl⟩, rfl⟩
    exact ⟨t + t', T.add_mem ht ht', logMonomial_add e y W t t'⟩

def exponentsVanishingAt (r d : ℕ) {c : ℕ} (i : Fin c) : AddSubmonoid ((Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)) where
  carrier := {t | t.2 (Sum.inl i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [ha, hb]

theorem mem_span_logMonomial_of_mem_monoidTermAlgebra (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) :
    ∀ x ∈ monoidTermAlgebra (vk := vk) e Q y W, x ∈ Submodule.span k (logMonomial e y W '' ((⊤ : AddSubmonoid ((Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ))) : Set _)) := by
  refine adjoin_le_span_logMonomial e y W ⊤ _ ?_
  rintro x ((⟨q, -, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · rw [monomialTerm_eq_smul_logMonomial e y W]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, rfl⟩)
  · exact Submodule.subset_span ⟨_, trivial, logMonomial_single e y W (Sum.inl j)⟩
  · exact Submodule.subset_span ⟨_, trivial, logMonomial_single e y W (Sum.inr j)⟩

theorem mem_span_exponentsVanishingAt_of_mem_comp (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (i : Fin c)
    {c' : ℕ} (ι : Fin c' → Fin c) (hι : ∀ j, ι j ≠ i) :
    ∀ x ∈ monoidTermAlgebra (vk := vk) e Q (y ∘ ι) W, x ∈ Submodule.span k (logMonomial e y W '' (exponentsVanishingAt r d i)) := by
  refine adjoin_le_span_logMonomial e y W (exponentsVanishingAt r d i) _ ?_
  rintro x ((⟨q, -, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · rw [monomialTerm_eq_smul_logMonomial e y W]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, by simp [exponentsVanishingAt], rfl⟩)
  · refine Submodule.subset_span ⟨(0, Finsupp.single (Sum.inl (ι j)) 1), ?_, logMonomial_single e y W (Sum.inl (ι j))⟩
    show (Finsupp.single (Sum.inl (ι j)) 1 : (Fin c ⊕ Fin d) →₀ ℕ) (Sum.inl i) = 0
    rw [Finsupp.single_apply, if_neg]
    intro h; exact hι j (Sum.inl_injective h)
  · refine Submodule.subset_span ⟨(0, Finsupp.single (Sum.inr j) 1), ?_, logMonomial_single e y W (Sum.inr j)⟩
    show (Finsupp.single (Sum.inr j) 1 : (Fin c ⊕ Fin d) →₀ ℕ) (Sum.inl i) = 0
    rw [Finsupp.single_apply, if_neg]
    intro h; cases h

theorem mul_mem_span_compl_exponentsVanishingAt (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (i : Fin c) (z : K)
    (hz : z ∈ Submodule.span k (logMonomial e y W '' ((⊤ : AddSubmonoid ((Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ))) : Set _))) :
    y i * z ∈ Submodule.span k (logMonomial e y W '' ((exponentsVanishingAt r d i : Set _)ᶜ)) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, -, rfl⟩ := hx
    refine Submodule.subset_span ⟨(0, Finsupp.single (Sum.inl i) 1) + t, ?_, ?_⟩
    · show ¬ (((0, Finsupp.single (Sum.inl i) 1) + t : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ)).2 (Sum.inl i) = 0)
      simp
    · rw [logMonomial_add, logMonomial_single]; rfl
  | zero => simp
  | add x x' _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem eq_zero_of_mem_monoidTermAlgebra_comp_of_eq_mul (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (i : Fin c)
    (hli : LogMonomialsLinearIndependent (k := k) e Q y W) {c' : ℕ} (ι : Fin c' → Fin c) (hι : ∀ j, ι j ≠ i) (x z : K)
    (hx : x ∈ monoidTermAlgebra (vk := vk) e Q (y ∘ ι) W) (hz : z ∈ monoidTermAlgebra (vk := vk) e Q y W) (h : x = y i * z) : x = 0 := by
  have hd := LinearIndependent.disjoint_span_image (s := (exponentsVanishingAt r d i : Set _)) (t := (exponentsVanishingAt r d i : Set _)ᶜ) hli disjoint_compl_right
  exact Submodule.disjoint_def.1 hd x (mem_span_exponentsVanishingAt_of_mem_comp e Q y W i ι hι x hx) (h ▸ mul_mem_span_compl_exponentsVanishingAt e y W i z (mem_span_logMonomial_of_mem_monoidTermAlgebra e Q y W z hz))

theorem monoidTermAlgebra_comp_le (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K)
    {c' : ℕ} (ι : Fin c' → Fin c) : monoidTermAlgebra (vk := vk) e Q (y ∘ ι) W ≤ monoidTermAlgebra (vk := vk) e Q y W := by
  refine Algebra.adjoin_mono ?_
  rintro x ((hx | ⟨j, rfl⟩) | hx)
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr ⟨ι j, rfl⟩)
  · exact Or.inr hx

theorem exists_add_mul_of_mem_monoidTermAlgebra (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (i : Fin c)
    {c' : ℕ} (ι : Fin c' → Fin c) (hι : ∀ j, j ≠ i → ∃ j', ι j' = j) :
    ∀ x ∈ monoidTermAlgebra (vk := vk) e Q y W, ∃ x₀ ∈ monoidTermAlgebra (vk := vk) e Q (y ∘ ι) W, ∃ z ∈ monoidTermAlgebra (vk := vk) e Q y W, x = x₀ + y i * z := by
  have hyi : y i ∈ monoidTermAlgebra (vk := vk) e Q y W := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hle := monoidTermAlgebra_comp_le (vk := vk) e Q y W ι
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx | ⟨j, rfl⟩) | hx
    · exact ⟨x, Algebra.subset_adjoin (Or.inl (Or.inl hx)), 0, Subalgebra.zero_mem _, by simp⟩
    · by_cases hj : j = i
      · subst hj; exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, by simp⟩
      · obtain ⟨j', rfl⟩ := hι j hj
        exact ⟨y (ι j'), Algebra.subset_adjoin (Or.inl (Or.inr ⟨j', rfl⟩)), 0, Subalgebra.zero_mem _, by simp⟩
    · exact ⟨x, Algebra.subset_adjoin (Or.inr hx), 0, Subalgebra.zero_mem _, by simp⟩
  | algebraMap a => exact ⟨_, Subalgebra.algebraMap_mem _ a, 0, Subalgebra.zero_mem _, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨a, ha, z, hz, rfl⟩ := hx
    obtain ⟨a', ha', z', hz', rfl⟩ := hx'
    exact ⟨a + a', Subalgebra.add_mem _ ha ha', z + z', Subalgebra.add_mem _ hz hz', by ring⟩
  | mul x x' _ _ hx hx' =>
    obtain ⟨a, ha, z, hz, rfl⟩ := hx
    obtain ⟨a', ha', z', hz', rfl⟩ := hx'
    refine ⟨a * a', Subalgebra.mul_mem _ ha ha', a * z' + z * a' + y i * z * z', ?_, by ring⟩
    exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hle ha) hz') (Subalgebra.mul_mem _ hz (hle ha')))
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hyi hz) hz')

theorem logMonomialsLinearIndependent_comp (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K)
    (hli : LogMonomialsLinearIndependent (k := k) e Q y W) {c' : ℕ} (ι : Fin c' → Fin c) (hι : Function.Injective ι) :
    LogMonomialsLinearIndependent (k := k) e Q (y ∘ ι) W := by
  have hφ : Function.Injective (Sum.map ι (id : Fin d → Fin d)) := Sum.map_injective.2 ⟨hι, Function.injective_id⟩
  have hinj : Function.Injective (fun t : (Fin r → ℤ) × ((Fin c' ⊕ Fin d) →₀ ℕ) =>
      ((t.1, t.2.mapDomain (Sum.map ι id)) : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ))) := by
    intro t t' h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Finsupp.mapDomain_injective hφ h.2)
  have := LinearIndependent.comp hli _ hinj
  unfold LogMonomialsLinearIndependent
  convert this using 1
  funext t
  simp only [Function.comp]
  rw [Finsupp.prod_mapDomain_index_inj hφ]
  congr 1
  refine Finsupp.prod_congr fun j _ => ?_
  rcases j with j | j <;> rfl

end Desingularization.SemistableReduction.LevelSubrings.LogMonomials
