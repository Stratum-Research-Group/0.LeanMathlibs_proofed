import Mathlib
import Foliation.AllRanks.Local.GoodLocus.IsotropyBaseChange

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [Algebra O O'] [IsLocalRing O] [IsLocalRing O'] [IsLocalHom (algebraMap O O')]
  {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k O' O'}

theorem exists_conormal_coeffs_of_isInvariantCotangentElt_extendedDerivations [IsNoetherianRing O] (hext : IsDerivationExtension TT ext) {c : ℕ} {f : Fin c → O} (hf : IsInvariantCotangentBasis TT f)
    {h : O'} (hI : h ∈ (maximalIdeal O).map (algebraMap O O')) (hcc : IsInvariantCotangentElt (extendedDerivations TT ext) h) :
    ∃ γ : Fin c → O', h - ∑ l, γ l * algebraMap O O' (f l) ∈ maximalIdeal O' ^ 2 := by
  classical
  obtain ⟨x, hxm, hx⟩ := exists_maximalIdeal_gens_finrank_cotangent O
  rw [← hx, Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at hI
  obtain ⟨A, hA⟩ := hI
  obtain ⟨p, C, Λ, hcC, hCind⟩ :=
    exists_decomposition_linearIndependent_over_extension (κ := ResidueField O) (κ' := ResidueField O') (fun i => residue O' (A i))
  choose l hl using fun (β : Fin p) i => residue_surjective (R := O) (Λ β i)
  choose Ch hCh using fun β => residue_surjective (R := O') (C β)

  have he : ∀ β, IsInvariantCotangentElt TT (∑ i, l β i * x i) := by
    intro β
    refine ⟨Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hxm i), fun Y hY => ?_⟩
    have h1 : ext Y h ∈ maximalIdeal O' := hcc.2 _ (ext_mem_extendedDerivations hY)
    rw [← hA] at h1
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, Function.comp_apply, hext.apply_algebraMap Y hY] at h1
    have h2 : ∑ i, A i * algebraMap O O' (Y (x i)) ∈ maximalIdeal O' := by
      have h3 : ∑ i, algebraMap O O' (x i) * ext Y (A i) ∈ maximalIdeal O' :=
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (map_nonunit _ _ (hxm i))
      have := sub_mem h1 h3
      rwa [← Finset.sum_sub_distrib, show (∑ i, (A i * algebraMap O O' (Y (x i)) +
        algebraMap O O' (x i) * ext Y (A i) - algebraMap O O' (x i) * ext Y (A i))) =
        ∑ i, A i * algebraMap O O' (Y (x i)) from Finset.sum_congr rfl fun i _ => by ring] at this
    have h4 : residue O' (∑ i, A i * algebraMap O O' (Y (x i))) =
        ∑ β, algebraMap (ResidueField O) (ResidueField O') (∑ i, Λ β i * residue O (Y (x i))) * C β := by
      simp only [map_sum, map_mul, ← ResidueField.algebraMap_residue, hcC, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ => by ring
    rw [(residue_eq_zero_iff _).2 h2] at h4
    have h5 := congrFun (hCind _ h4.symm) β
    rw [← residue_eq_zero_iff, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_sum, map_add, map_mul, hl]
    have h6 : ∑ i, (Λ β i * residue O (Y (x i)) + residue O (x i) * residue O (Y (l β i))) =
        ∑ i, Λ β i * residue O (Y (x i)) := Finset.sum_congr rfl fun i _ => by
      rw [(residue_eq_zero_iff _).2 (hxm i), zero_mul, add_zero]
    rw [h6]; simpa using h5
  choose B hB using fun β => hf.2.1 _ (he β)
  refine ⟨fun l => ∑ β, Ch β * algebraMap O O' (B β l), ?_⟩

  have t1 : h - ∑ β, Ch β * algebraMap O O' (∑ i, l β i * x i) ∈ maximalIdeal O' ^ 2 := by
    have e : h - ∑ β, Ch β * algebraMap O O' (∑ i, l β i * x i) =
        ∑ i, (A i - ∑ β, Ch β * algebraMap O O' (l β i)) * algebraMap O O' (x i) := by
      rw [← hA]
      simp only [map_sum, map_mul, Function.comp_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun β i => Ch β * (algebraMap O O' (l β i) * algebraMap O O' (x i)))]
    rw [e, sq]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul ?_ (map_nonunit _ _ (hxm i))
    rw [← residue_eq_zero_iff, map_sub, map_sum, hcC i, sub_eq_zero]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, ← ResidueField.algebraMap_residue, hl, hCh, mul_comm]
  have t2 : ∀ β, algebraMap O O' (∑ i, l β i * x i) - ∑ l', algebraMap O O' (B β l') * algebraMap O O' (f l')
      ∈ maximalIdeal O' ^ 2 := by
    intro β
    have := algebraMap_mem_maximalIdeal_sq_of_mem_sq (O' := O') (hB β)
    simpa [map_sub, map_sum, map_mul] using this
  have e : h - ∑ l', (∑ β, Ch β * algebraMap O O' (B β l')) * algebraMap O O' (f l') =
      (h - ∑ β, Ch β * algebraMap O O' (∑ i, l β i * x i)) +
      ∑ β, Ch β * (algebraMap O O' (∑ i, l β i * x i) -
        ∑ l', algebraMap O O' (B β l') * algebraMap O O' (f l')) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (f := fun l' β => Ch β * (algebraMap O O' (B β l') * algebraMap O O' (f l')))]
    ring
  rw [e]
  exact add_mem t1 (Ideal.sum_mem _ fun β _ => Ideal.mul_mem_left _ _ (t2 β))

theorem sum_finSumFinEquiv_symm {M : Type*} [AddCommMonoid M] {c e : ℕ} (F : Fin c ⊕ Fin e → M) :
    ∑ i : Fin (c + e), F (finSumFinEquiv.symm i) = ∑ j, F (Sum.inl j) + ∑ t, F (Sum.inr t) := by
  rw [Equiv.sum_comp finSumFinEquiv.symm F, Fintype.sum_sum_type]

def conormalBasisAppend {c e : ℕ} (f : Fin c → O) (g : Fin e → O') : Fin (c + e) → O' :=
  fun i => Sum.elim (fun j => algebraMap O O' (f j)) g (finSumFinEquiv.symm i)

theorem exists_isInvariantCotangentBasis_extendedDerivations_extending [IsRegularLocalRing O] [IsRegularLocalRing O'] [Module.Flat O O']
    (hF : IsRegularLocalRing (O' ⧸ (maximalIdeal O).map (algebraMap O O'))) (hext : IsDerivationExtension TT ext)
    {c : ℕ} {f : Fin c → O} (hf : IsInvariantCotangentBasis TT f) :
    ∃ (e : ℕ) (g : Fin e → O'), IsInvariantCotangentBasis (extendedDerivations TT ext) (conormalBasisAppend f g) := by
  classical
  let Q : Submodule O' O' := maximalIdeal O' ^ 2 ⊔ Ideal.span (Set.range fun j => algebraMap O O' (f j))
  have hmQ : maximalIdeal O' • (maximalIdeal O' : Submodule O' O') ≤ Q := by
    rw [Ideal.smul_eq_mul, ← sq]; exact le_sup_left
  obtain ⟨e, g, hg1, hg2, hg3⟩ := exists_basis_modulo_of_fg (maximalIdeal O' : Submodule O' O') (conormalIdeal (extendedDerivations TT ext)) Q
    (fun _ h => h.1) hmQ (IsNoetherian.noetherian _)
  have hmemQ : ∀ z, z ∈ Q → ∃ w ∈ maximalIdeal O' ^ 2, ∃ cc : Fin c → O',
      z = w + ∑ j, cc j * algebraMap O O' (f j) := by
    intro z hz
    obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨cc, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hy
    exact ⟨w, hw, cc, rfl⟩
  refine ⟨e, g, fun i => ?_, fun y hy => ?_, fun d hd i => ?_⟩
  · rcases h : finSumFinEquiv.symm i with j | t
    · simp only [conormalBasisAppend, h, Sum.elim_inl]; exact isInvariantCotangentElt_extendedDerivations_algebraMap hext (hf.1 j)
    · simp only [conormalBasisAppend, h, Sum.elim_inr]; exact hg1 t
  · obtain ⟨b, hb⟩ := hg2 y hy
    obtain ⟨w, hw, cc, hcc⟩ := hmemQ _ hb
    refine ⟨fun i => Sum.elim cc b (finSumFinEquiv.symm i), ?_⟩
    have e1 : ∑ i, Sum.elim cc b (finSumFinEquiv.symm i) * conormalBasisAppend f g i =
        ∑ j, cc j * algebraMap O O' (f j) + ∑ t, b t * g t := by
      simp only [conormalBasisAppend]
      rw [sum_finSumFinEquiv_symm (fun x => Sum.elim cc b x * Sum.elim (fun j => algebraMap O O' (f j)) g x)]
      simp
    rw [e1]
    have : y - (∑ j, cc j * algebraMap O O' (f j) + ∑ t, b t * g t) = w := by
      rw [← sub_sub, sub_right_comm]
      simp only [smul_eq_mul] at hcc
      rw [hcc]; ring
    rw [this]; exact hw
  ·
    have e1 : ∑ i, d i * conormalBasisAppend f g i = ∑ j, d (finSumFinEquiv (Sum.inl j)) * algebraMap O O' (f j) +
        ∑ t, d (finSumFinEquiv (Sum.inr t)) * g t := by
      have := sum_finSumFinEquiv_symm (fun x => d (finSumFinEquiv x) * Sum.elim (fun j => algebraMap O O' (f j)) g x)
      simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr] at this
      rw [← this]; rfl
    rw [e1] at hd
    have hgQ : ∑ t, d (finSumFinEquiv (Sum.inr t)) • g t ∈ Q := by
      have : ∑ t, d (finSumFinEquiv (Sum.inr t)) • g t =
          (∑ j, d (finSumFinEquiv (Sum.inl j)) * algebraMap O O' (f j) +
            ∑ t, d (finSumFinEquiv (Sum.inr t)) * g t) -
          ∑ j, d (finSumFinEquiv (Sum.inl j)) * algebraMap O O' (f j) := by
        simp [smul_eq_mul]
      rw [this]
      exact sub_mem (le_sup_left (a := maximalIdeal O' ^ 2) hd)
        (le_sup_right (a := maximalIdeal O' ^ 2) (Ideal.sum_mem _ fun j _ =>
          Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)))
    have hdb := hg3 _ hgQ
    have hsq : ∑ t, d (finSumFinEquiv (Sum.inr t)) * g t ∈ maximalIdeal O' ^ 2 := by
      rw [sq]; exact Ideal.sum_mem _ fun t _ => Ideal.mul_mem_mul (hdb t) (hg1 t).1
    have hdc := cotangent_map_injective_of_flat_regularFibre hF f (fun j => (hf.1 j).1) hf.2.2 _ (by
      have := sub_mem hd hsq; rwa [add_sub_cancel_right] at this)
    rcases h : finSumFinEquiv.symm i with j | t
    · have : i = finSumFinEquiv (Sum.inl j) := by rw [← h, Equiv.apply_symm_apply]
      rw [this]; exact hdc j
    · have : i = finSumFinEquiv (Sum.inr t) := by rw [← h, Equiv.apply_symm_apply]
      rw [this]; exact hdb t

end Foliation.AllRanks.Local.GoodLocus
