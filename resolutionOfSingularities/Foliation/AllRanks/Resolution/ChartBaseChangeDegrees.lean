import Foliation.AllRanks.Resolution.ChartBaseChangeMaps
import Foliation.AllRanks.Resolution.ChartBasisBaseChange

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ChartBaseChange

open Polynomial Resolution BlowupChartGenerators

variable {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (σ : M →+* M')
  (D' : Fin Δ.rank → IntDerivation M') (ci : BlowupChartData M Δ.rank)

theorem act_map_baseChange (hC : Δ.CompatibleDerivations σ D') (η : Fin Δ.rank → M) (f : M) :
    (Δ.baseChange σ D').action (fun j => σ (η j)) (σ f) = σ (Δ.action η f) := by
  unfold DerivationDatum.action
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [_root_.map_mul]
  exact congrArg _ (hC j f)

theorem act_sum_smul_add_sum_smul (Δ' : DerivationDatum M') (Y : Fin ci.numContacts → Fin Δ'.rank → M') (β : Fin ci.complementRank → Fin Δ'.rank → M')
    (a : Fin ci.numContacts → M') (b : Fin ci.complementRank → M') (g : M') :
    Δ'.action (∑ l, a l • Y l + ∑ t, b t • β t) g = ∑ l, a l * Δ'.action (Y l) g + ∑ t, b t * Δ'.action (β t) g := by
  unfold DerivationDatum.action
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> (rw [Finset.sum_comm]; simp only [mul_assoc])

theorem baseChange_act_sum_smul_add_sum_smul (a : Fin ci.numContacts → M') (b : Fin ci.complementRank → M') (g : M') :
    (Δ.baseChange σ D').action (∑ l, a l • (fun i => σ (ci.transversalField l i)) + ∑ t, b t • (fun i => σ (ci.β t i))) g =
      ∑ l, a l * (Δ.baseChange σ D').action (fun i => σ (ci.transversalField l i)) g +
        ∑ t, b t * (Δ.baseChange σ D').action (fun i => σ (ci.β t i)) g :=
  act_sum_smul_add_sum_smul Δ ci (Δ.baseChange σ D') _ _ a b g

theorem act_zero_right (Δ' : DerivationDatum M') (η : Fin Δ'.rank → M') : Δ'.action η 0 = 0 := by
  unfold DerivationDatum.action; simp

theorem act_add_right (Δ' : DerivationDatum M') (η : Fin Δ'.rank → M') (f g : M') :
    Δ'.action η (f + g) = Δ'.action η f + Δ'.action η g := by
  unfold DerivationDatum.action; simp [mul_add, Finset.sum_add_distrib]

theorem act_mul_right (Δ' : DerivationDatum M') (η : Fin Δ'.rank → M') (f g : M') :
    Δ'.action η (f * g) = f * Δ'.action η g + g * Δ'.action η f := by
  unfold DerivationDatum.action
  simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by ring)

section decomp

variable (hU : ∀ η : Fin Δ.rank → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t)
include hU

theorem exists_decomposition_mapped_basis (η : Fin Δ.rank → M') : ∃ cd : (Fin ci.numContacts → M') × (Fin ci.complementRank → M'),
    η = ∑ l, cd.1 l • (fun i => σ (ci.transversalField l i)) + ∑ t, cd.2 t • (fun i => σ (ci.β t i)) := by
  classical
  choose cd hcd _ using fun i : Fin Δ.rank => hU (Pi.single i 1)
  refine ⟨(fun l => ∑ i, η i * σ ((cd i).1 l), fun t => ∑ i, η i * σ ((cd i).2 t)), ?_⟩
  funext j
  have hj : ∀ i, (Pi.single i (1 : M') : Fin Δ.rank → M') j =
      ∑ l, σ ((cd i).1 l) * σ (ci.transversalField l j) + ∑ t, σ ((cd i).2 t) * σ (ci.β t j) := by
    intro i
    have := congrArg σ (congrFun (hcd i) j)
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, _root_.map_add, _root_.map_sum,
      _root_.map_mul] at this
    rw [← this]
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_apply, hij]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc η j = ∑ i, η i * (Pi.single i (1 : M') : Fin Δ.rank → M') j := by
        simp [Pi.single_apply]
    _ = ∑ i, η i * (∑ l, σ ((cd i).1 l) * σ (ci.transversalField l j) + ∑ t, σ ((cd i).2 t) * σ (ci.β t j)) :=
        Finset.sum_congr rfl (fun i _ => by rw [hj i])
    _ = _ := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1 <;> (rw [Finset.sum_comm]; simp only [mul_assoc])

theorem existsUnique_decomposition_mapped_basis : ∀ η : Fin Δ.rank → M', ∃! cd : (Fin ci.numContacts → M') × (Fin ci.complementRank → M'),
    η = ∑ l, cd.1 l • (fun i => σ (ci.transversalField l i)) + ∑ t, cd.2 t • (fun i => σ (ci.β t i)) := by
  intro η
  obtain ⟨cd, hcd⟩ := exists_decomposition_mapped_basis Δ σ ci hU η
  refine ⟨cd, hcd, fun y hy => ?_⟩
  have h0 : ∀ i, ∑ l, (y.1 l - cd.1 l) * ((fun _ => (1 : M')) l * σ (ci.transversalField l i)) +
      ∑ t, (y.2 t - cd.2 t) * σ (ci.β t i) = 0 := by
    intro i
    have e1 := congrFun hy i
    have e2 := congrFun hcd i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    simp only [one_mul, sub_mul, Finset.sum_sub_distrib]
    linear_combination e2 - e1
  obtain ⟨ha, hb⟩ := ChartBasis.eq_zero_of_sum_scaled_baseChange_eq_zero ci hU σ (fun _ => 1) (fun _ => isUnit_one) _ _ h0
  exact Prod.ext (_root_.funext fun l => sub_eq_zero.mp (ha l)) (_root_.funext fun t => sub_eq_zero.mp (hb t))

end decomp

theorem rees_le_of_le (S : Set (M' × ℚ)) {e e' : ℚ} (h : e' ≤ e) : reesOfGens S e ≤ reesOfGens S e' := by
  unfold reesOfGens
  refine Ideal.span_mono ?_
  rintro y ⟨l, hl, he, rfl⟩
  exact ⟨l, hl, h.trans he, rfl⟩

theorem exists_lt_of_mem_reverse_take_ofFn {α : Type*} {p : ℕ} (x : Fin p → α) (i : ℕ) (y : α)
    (hy : y ∈ ((List.ofFn x).take i).reverse) : ∃ m : Fin p, m.val < i ∧ y = x m := by
  rw [List.mem_reverse, List.mem_iff_getElem] at hy
  obtain ⟨n, hn, rfl⟩ := hy
  have hn' : n < min i p := by rw [List.length_take, List.length_ofFn] at hn; exact hn
  refine ⟨⟨n, by omega⟩, show n < i by omega, ?_⟩
  simp [List.getElem_take, List.getElem_ofFn]

theorem mem_reverse_take_ofFn {α : Type*} {p : ℕ} (x : Fin p → α) (i : ℕ) (m : Fin p) (hm : m.val < i) :
    x m ∈ ((List.ofFn x).take i).reverse := by
  rw [List.mem_reverse, List.mem_iff_getElem]
  refine ⟨m.val, by rw [List.length_take, List.length_ofFn]; omega, ?_⟩
  simp [List.getElem_take, List.getElem_ofFn]

theorem hasDegree_Jr_baseChange (hC : Δ.CompatibleDerivations σ D')
    (hU : ∀ η : Fin Δ.rank → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t)
    (hY : ∀ l i, Δ.action (fun j => ci.transversalField l (Fin.cast rfl j)) (ci.contact i) = if l = i then 1 else 0)
    (hβ : ∀ t i, Δ.action (fun j => ci.β t (Fin.cast rfl j)) (ci.contact i) = 0)
    (i : ℕ) (d : ℚ) (hd : 0 ≤ d)
    (hH : ∀ η ∈ Δ.fieldsVanishingOn ((List.ofFn ci.contact).take i).reverse, Δ.HasDegree ci.reesIdeal η d) :
    ∀ η ∈ (Δ.baseChange σ D').fieldsVanishingOn ((List.ofFn (chartInputMap σ ci).contact).take i).reverse,
      (Δ.baseChange σ D').HasDegree (chartInputMap σ ci).reesIdeal η d := by
  classical
  intro η hη e y hy
  obtain ⟨cd, hcd⟩ := exists_decomposition_mapped_basis Δ σ ci hU η

  have hYG : ∀ l : Fin ci.numContacts, i ≤ l.val → ci.transversalField l ∈ Δ.fieldsVanishingOn ((List.ofFn ci.contact).take i).reverse := by
    intro l hl z hz
    obtain ⟨m, hm, rfl⟩ := exists_lt_of_mem_reverse_take_ofFn ci.contact i z hz
    have := hY l m
    rw [if_neg (by rintro rfl; omega)] at this
    exact this
  have hβG : ∀ t, ci.β t ∈ Δ.fieldsVanishingOn ((List.ofFn ci.contact).take i).reverse := by
    intro t z hz
    obtain ⟨m, _, rfl⟩ := exists_lt_of_mem_reverse_take_ofFn ci.contact i z hz
    exact hβ t m

  have hc0 : ∀ l : Fin ci.numContacts, l.val < i → cd.1 l = 0 := by
    intro l hl
    have h1 := hη _ (mem_reverse_take_ofFn (chartInputMap σ ci).contact i l hl)
    rw [hcd, baseChange_act_sum_smul_add_sum_smul Δ σ D' ci] at h1
    have hY' : ∀ m, (Δ.baseChange σ D').action (fun j => σ (ci.transversalField m j)) (σ (ci.contact l)) = if m = l then 1 else 0 := by
      intro m
      rw [act_map_baseChange Δ σ D' hC, show Δ.action (ci.transversalField m) (ci.contact l) = Δ.action (fun j => ci.transversalField m (Fin.cast rfl j)) (ci.contact l) from rfl,
        hY m l]
      split_ifs <;> simp
    have hβ' : ∀ t, (Δ.baseChange σ D').action (fun j => σ (ci.β t j)) (σ (ci.contact l)) = 0 := by
      intro t
      rw [act_map_baseChange Δ σ D' hC, show Δ.action (ci.β t) (ci.contact l) = Δ.action (fun j => ci.β t (Fin.cast rfl j)) (ci.contact l) from rfl,
        hβ t l, _root_.map_zero]
    simp only [show (chartInputMap σ ci).contact l = σ (ci.contact l) from rfl, hY', hβ', mul_zero, Finset.sum_const_zero,
      add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    exact h1

  have hgen : ∀ z ∈ ci.reesIdeal e, (Δ.baseChange σ D').action η (σ z) ∈ (chartInputMap σ ci).reesIdeal (e - d) := by
    intro z hz
    rw [jr_chartInputMap, hcd, baseChange_act_sum_smul_add_sum_smul Δ σ D' ci]
    refine Ideal.add_mem _ (Ideal.sum_mem _ (fun l _ => ?_)) (Ideal.sum_mem _ (fun t _ => ?_))
    · by_cases hl : l.val < i
      · rw [hc0 l hl, zero_mul]; exact Ideal.zero_mem _
      · rw [act_map_baseChange Δ σ D' hC]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem σ (hH _ (hYG l (by omega)) e z hz))
    · rw [act_map_baseChange Δ σ D' hC]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem σ (hH _ (hβG t) e z hz))
  rw [jr_chartInputMap] at hy
  rw [Ideal.map, Ideal.span] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact hgen z hz
  | zero => rw [ChartBaseChange.act_zero_right]; exact Ideal.zero_mem _
  | add x z _ _ hx hz => rw [ChartBaseChange.act_add_right]; exact Ideal.add_mem _ hx hz
  | smul m x hxmem hx =>
    rw [smul_eq_mul, ChartBaseChange.act_mul_right]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ ?_)
    have : x ∈ (chartInputMap σ ci).reesIdeal e := by
      rw [jr_chartInputMap]
      exact hxmem
    exact rees_le_of_le _ (by linarith) this

end Foliation.AllRanks.Resolution.ChartBaseChange
