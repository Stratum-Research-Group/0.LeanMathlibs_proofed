import Mathlib
import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart

namespace Foliation.Curves.Local.BoundedCase

open IsLocalRing Uniformization

section
variable {S : Type*} [CommRing S] [IsLocalRing S]

lemma span_eq_top_of_ideal_span_eq_maximalIdeal {ι : Type*} (z : ι → maximalIdeal S)
    (h : Ideal.span (Set.range fun i => (z i : S)) = maximalIdeal S) :
    Submodule.span S (Set.range z) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (maximalIdeal S).subtype) Subtype.val_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  exact h

variable [IsNoetherianRing S]

theorem toCotangent_linearIndependent_and_span_eq_top {ι : Type*} [Fintype ι] (z : ι → maximalIdeal S)
    (h : Ideal.span (Set.range fun i => (z i : S)) = maximalIdeal S)
    (hdim : ringKrullDim S = ((Fintype.card ι : ℕ) : WithBot ℕ∞)) :
    LinearIndependent (ResidueField S) (fun i => (maximalIdeal S).toCotangent (z i)) ∧
      Submodule.span (ResidueField S)
        (Set.range fun i => (maximalIdeal S).toCotangent (z i)) = ⊤ := by
  have hsp : Submodule.span (ResidueField S)
      (Set.range fun i => (maximalIdeal S).toCotangent (z i)) = ⊤ := by
    rw [show (Set.range fun i => (maximalIdeal S).toCotangent (z i)) =
      (maximalIdeal S).toCotangent '' Set.range z from Set.range_comp _ _]
    exact CotangentSpace.span_image_eq_top_iff.mpr (span_eq_top_of_ideal_span_eq_maximalIdeal z h)
  refine ⟨linearIndependent_of_top_le_span_of_card_le_finrank hsp.ge ?_, hsp⟩
  rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  have := ringKrullDim_le_spanFinrank_maximalIdeal S
  rw [hdim] at this
  exact_mod_cast this

end

section Block
variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] [IsLocalRing S] [IsNoetherianRing S]

theorem isNilpotent_lin_iff_block {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (D : Derivation k S S) (hD : ∀ s, D s ∈ maximalIdeal S)
    (x : ι → S) (u : κ → S) (hx : ∀ i, x i ∈ maximalIdeal S) (hu : ∀ p, u p ∈ maximalIdeal S)
    (hspan : Ideal.span (Set.range (Sum.elim x u)) = maximalIdeal S)
    (hdim : ringKrullDim S = ((Fintype.card ι + Fintype.card κ : ℕ) : WithBot ℕ∞))
    (α : ι → S) (hα : ∀ i, D (x i) = α i * x i)
    (δ : κ → Derivation k S S) (hδx : ∀ q i, δ q (x i) = 0)
    (hδu : ∀ q p, δ q (u p) = if p = q then 1 else 0) :
    IsNilpotent (derivationLinearPart D hD) ↔ (∀ i, α i ∈ maximalIdeal S) ∧
      ∃ n : ℕ, ∀ p q, ((Matrix.of fun p q => δ q (D (u p))) ^ n) p q ∈ maximalIdeal S := by
  classical
  have hz : ∀ e, Sum.elim x u e ∈ maximalIdeal S := by
    intro e; cases e with
    | inl i => exact hx i
    | inr p => exact hu p
  let zm : ι ⊕ κ → maximalIdeal S := fun e => ⟨Sum.elim x u e, hz e⟩
  let B : ι ⊕ κ → CotangentSpace S := fun e => (maximalIdeal S).toCotangent (zm e)
  have hB := toCotangent_linearIndependent_and_span_eq_top zm hspan (by rw [hdim, Fintype.card_sum])
  let U : Submodule (ResidueField S) (CotangentSpace S) :=
    Submodule.span (ResidueField S) (Set.range fun i => B (.inl i))
  have hXU : ∀ i, B (.inl i) ∈ U := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hsU : ∀ (a : S) i, a • B (.inl i) ∈ U := by
    intro a i; rw [← residue_smul_cotangentSpace]; exact U.smul_mem _ (hXU i)

  have f1 : ∀ i, derivationLinearPart D hD (B (.inl i)) = residue S (α i) • B (.inl i) := by
    intro i
    rw [residue_smul_cotangentSpace]
    show derivationLinearPart D hD ((maximalIdeal S).toCotangent (zm (.inl i))) = _
    rw [derivationLinearPart_toCotangent, ← map_smul]
    congr 1
    ext
    simp [zm, hα]

  have f2 : ∀ (g : S) (hg : g ∈ maximalIdeal S),
      (maximalIdeal S).toCotangent ⟨g, hg⟩ - ∑ q, residue S (δ q g) • B (.inr q) ∈ U := by
    intro g hg
    have hg2 := hg
    rw [← hspan] at hg2
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hg2
    have hδg : ∀ q, residue S (δ q g) = residue S (a (.inr q)) := by
      intro q
      have h1 : δ q g = (∑ e, Sum.elim x u e * δ q (a e)) + a (.inr q) := by
        rw [← ha, map_sum]
        simp only [smul_eq_mul, Derivation.leibniz, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        rw [Fintype.sum_sum_type]
        simp [hδx, hδu]
      rw [h1, map_add, (residue_eq_zero_iff _).mpr, zero_add]
      exact Submodule.sum_mem _ fun e _ => Ideal.mul_mem_right _ _ (hz e)
    have hg' : (maximalIdeal S).toCotangent ⟨g, hg⟩ = ∑ e, a e • B e := by
      have : (⟨g, hg⟩ : maximalIdeal S) = ∑ e, a e • zm e := by
        ext; simp [zm, ← ha]
      rw [this, map_sum]
      simp only [map_smul, B]
    rw [hg', Fintype.sum_sum_type]
    simp only [hδg, residue_smul_cotangentSpace, add_sub_cancel_right]
    exact Submodule.sum_mem _ fun i _ => hsU _ i

  have f3 : ∀ p, derivationLinearPart D hD (B (.inr p)) -
      ∑ q, residue S (δ q (D (u p))) • B (.inr q) ∈ U := by
    intro p
    have := f2 (D (u p)) (hD _)
    show derivationLinearPart D hD ((maximalIdeal S).toCotangent (zm (.inr p))) - _ ∈ U
    rw [derivationLinearPart_toCotangent]
    exact this

  have f4 : ∀ w ∈ U, derivationLinearPart D hD w ∈ U := by
    intro w hw
    have hle : U ≤ U.comap (derivationLinearPart D hD) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      show derivationLinearPart D hD (B (.inl i)) ∈ U
      rw [f1]; exact U.smul_mem _ (hXU i)
    exact hle hw
  let Hb : Matrix κ κ (ResidueField S) := (Matrix.of fun p q => δ q (D (u p))).map (residue S)
  have hHb : ∀ n, Hb ^ n = ((Matrix.of fun p q => δ q (D (u p))) ^ n).map (residue S) := by
    intro n
    simp only [Hb, ← RingHom.mapMatrix_apply, map_pow]

  have f5 : ∀ n p, (derivationLinearPart D hD ^ n) (B (.inr p)) - ∑ q, (Hb ^ n) p q • B (.inr q) ∈ U := by
    intro n
    induction n with
    | zero =>
      intro p
      simp [Matrix.one_apply]
    | succ n ih =>
      intro p
      have key : (derivationLinearPart D hD ^ (n + 1)) (B (.inr p)) - ∑ s, (Hb ^ (n + 1)) p s • B (.inr s) =
          derivationLinearPart D hD ((derivationLinearPart D hD ^ n) (B (.inr p)) - ∑ q, (Hb ^ n) p q • B (.inr q)) +
          ∑ q, (Hb ^ n) p q • (derivationLinearPart D hD (B (.inr q)) - ∑ s, Hb q s • B (.inr s)) := by
        rw [pow_succ', Module.End.mul_apply, pow_succ]
        simp only [Matrix.mul_apply, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, map_sub,
          map_sum, map_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm (f := fun s q => ((Hb ^ n) p q * Hb q s) • B (.inr s))]
        abel
      rw [key]
      refine add_mem (f4 _ (ih p)) (Submodule.sum_mem _ fun q _ => U.smul_mem _ ?_)
      simpa [Hb] using f3 q
  constructor
  · rintro ⟨N, hN⟩
    constructor
    · intro i
      have hpow : ∀ n, (derivationLinearPart D hD ^ n) (B (.inl i)) = residue S (α i) ^ n • B (.inl i) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, f1, smul_smul, pow_succ]
      have h0 := hpow N
      rw [hN, LinearMap.zero_apply] at h0
      have hne : B (.inl i) ≠ 0 := hB.1.ne_zero (.inl i)
      have := (smul_eq_zero.mp h0.symm).resolve_right hne
      exact (residue_eq_zero_iff _).mp ((IsNilpotent.eq_zero ⟨N, this⟩))
    · refine ⟨N, fun p q => ?_⟩
      have h5 := f5 N p
      rw [hN, LinearMap.zero_apply, zero_sub] at h5
      have h6 := U.neg_mem h5
      rw [neg_neg] at h6
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h6
      have hli := Fintype.linearIndependent_iff.mp hB.1
        (Sum.elim d (fun q => -(Hb ^ N) p q)) (by
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
          rw [hd]; exact add_neg_cancel _)
      have hq := hli (.inr q)
      simp only [Sum.elim_inr, neg_eq_zero] at hq
      rw [hHb, Matrix.map_apply] at hq
      exact (residue_eq_zero_iff _).mp hq
  · rintro ⟨hα0, n, hn⟩
    have hX0 : ∀ i, derivationLinearPart D hD (B (.inl i)) = 0 := by
      intro i; rw [f1, (residue_eq_zero_iff _).mpr (hα0 i), zero_smul]
    have hU0 : ∀ w ∈ U, derivationLinearPart D hD w = 0 := by
      intro w hw
      have hle : U ≤ LinearMap.ker (derivationLinearPart D hD) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hX0 i
      exact hle hw
    have hHn : Hb ^ n = 0 := by
      ext p q
      rw [hHb, Matrix.map_apply, (residue_eq_zero_iff _).mpr (hn p q), Matrix.zero_apply]
    refine ⟨n + 1, LinearMap.ext_on_range hB.2 fun e => ?_⟩
    cases e with
    | inl i =>
      show (derivationLinearPart D hD ^ (n + 1)) (B (.inl i)) = 0
      rw [pow_succ, Module.End.mul_apply, hX0, map_zero]
    | inr p =>
      show (derivationLinearPart D hD ^ (n + 1)) (B (.inr p)) = 0
      have h5 := f5 n p
      simp only [hHn, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at h5
      rw [pow_succ', Module.End.mul_apply]
      exact hU0 _ h5

end Block

end Foliation.Curves.Local.BoundedCase
