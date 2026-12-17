import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SimpleRoot
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OrthonormalReduction

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {p : ℕ} [hp : Fact p.Prime] [CharP M p]

lemma comp_mem_closure {σ : Type} [Fintype σ] [DecidableEq σ] (F0 : Subfield M) (w : σ → M)
    (horth : ∀ (a : (σ → Fin p) → M) J, ‖a J‖ ^ p ≤ ‖∑ I, monicPolynomial w I * a I ^ p‖)
    (hF0 : ∀ y ∈ F0, y ∈ SupportSet (p := p) F0 w)
    (x : M) (hx : x ∈ closure (F0 : Set M)) (a : (σ → Fin p) → M)
    (ha : x = ∑ I, monicPolynomial w I * a I ^ p) (J : σ → Fin p) : a J ∈ closure (F0 : Set M) := by
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hx (ε ^ p) (by positivity)
  obtain ⟨b, hb, rfl⟩ := hF0 y hy
  refine ⟨b J, hb J, ?_⟩
  have h := horth (a - b) J
  have e : ∑ I, monicPolynomial w I * (a - b) I ^ p = x - ∑ I, monicPolynomial w I * b I ^ p := by
    rw [ha, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Pi.sub_apply, sub_pow_char]
    ring
  rw [e, ← dist_eq_norm, Pi.sub_apply, ← dist_eq_norm] at h
  exact lt_of_pow_lt_pow_left₀ p hε.le (h.trans_lt hxy)

theorem orthonormalSystem_adjoin_simpleRoot (K' K1 : Subfield M) {j e : ℕ} (u : Fin j → K') (s : Fin e → M) (θ : M)
    (g : Polynomial M) (hu : IsOrthogonalBasis p u) (hw : IsOrthogonalBasis p (Sum.elim (fun a => (u a : M)) s))
    (hg : ∀ i, g.coeff i ∈ K' ⊔ Subfield.closure (Set.range s)) (h0 : g.eval θ = 0)
    (h1 : (Polynomial.derivative g).eval θ ≠ 0)
    (hK1 : (K1 : Set M) = closure ((K' ⊔ Subfield.closure (insert θ (Set.range s)) : Subfield M) : Set M)) :
    OrthonormalSystem (p ^ 1) (monicPolynomial (p := p) (Sum.elim (fun a => (u a : M)) s)) K1 := by
  set w : Fin j ⊕ Fin e → M := Sum.elim (fun a => (u a : M)) s with hwdef
  set F0 : Subfield M := K' ⊔ Subfield.closure (insert θ (Set.range s)) with hF0def
  have hwF0 : ∀ m, w m ∈ F0 := by
    rintro (a | b)
    · exact (le_sup_left : K' ≤ F0) (u a).2
    · exact (le_sup_right : _ ≤ F0) (Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
  have hθF0 : θ ∈ F0 := (le_sup_right : _ ≤ F0) (Subfield.subset_closure (Set.mem_insert _ _))
  have hK'S : K' ≤ SupportSubspace (p := p) hwF0 := by
    intro x hx
    obtain ⟨a, ha⟩ := hu.1 ⟨x, hx⟩
    have hx' : x = ∑ I, (∏ m, (u m : M) ^ (I m : ℕ)) * (a I : M) ^ p := by
      have := congrArg Subtype.val ha
      push_cast at this
      exact this
    rw [hx']
    exact Subfield.sum_mem _ fun I _ => Subfield.mul_mem _
      (Subfield.prod_mem _ fun m _ => Subfield.pow_mem _ (generator_mem_subring hwF0 (Sum.inl m)) _)
      (pow_char_mem_subring hwF0 ((le_sup_left : K' ≤ F0) (a I).2))
  have hsS : ∀ b, s b ∈ SupportSubspace (p := p) hwF0 := fun b => generator_mem_subring hwF0 (Sum.inr b)
  have hL : K' ⊔ Subfield.closure (Set.range s) ≤ SupportSubspace (p := p) hwF0 :=
    sup_le hK'S (Subfield.closure_le.2 (by rintro _ ⟨b, rfl⟩; exact hsS b))
  have hθS : θ ∈ SupportSubspace (p := p) hwF0 := by
    have := simple_root_mem (p := p) _ g hg θ h0 h1
    exact (Subfield.closure_le.2 (Set.union_subset hL
      (Set.singleton_subset_iff.2 (pow_char_mem_subring hwF0 hθF0)))) this
  have hF0S : F0 ≤ SupportSubspace (p := p) hwF0 :=
    sup_le hK'S (Subfield.closure_le.2 (Set.insert_subset hθS (Set.range_subset_iff.2 hsS)))
  have hwle : ∀ m, ‖w m‖ ≤ 1 := (hw.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2
  refine ⟨fun I => ?_, fun I => ?_, fun x => ?_, fun a J => ?_, fun x hx a ha J => ?_⟩
  · rw [monicPolynomial, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => by positivity)
      fun m _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hwle m)
  · show _ ∈ (K1 : Set M)
    rw [hK1]
    exact subset_closure (Subfield.prod_mem _ fun m _ => Subfield.pow_mem _ (hwF0 m) _)
  · obtain ⟨a, ha⟩ := hw.1 x
    exact ⟨a, by rw [pow_one]; exact ha⟩
  · rw [pow_one]
    exact (hw.2 a J).1
  · rw [pow_one] at ha
    have hx' : x ∈ closure (F0 : Set M) := hK1 ▸ hx
    show a J ∈ (K1 : Set M)
    rw [hK1]
    exact comp_mem_closure F0 w (fun a J => (hw.2 a J).1) (fun y hy => hF0S hy) x hx' a ha J

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OrthonormalReduction
