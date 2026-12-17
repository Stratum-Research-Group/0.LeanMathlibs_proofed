import Mathlib
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PIndependentFamily
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness IsLocalRing

theorem maximalIdeal_eq_bot_of_isPIndependent_residue {C : Type*} [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    (p : ℕ) [hp : Fact p.Prime] [CharP C p] (d : ℕ) (W : Fin d → C)
    (hgen : ∀ f : C, ∃ c : (Fin d → Fin p) → C,
      f = ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ p)
    (hind : ∀ c : (Fin d → Fin p) → ResidueField C,
      ∑ β, (∏ i, residue C (W i) ^ (β i : ℕ)) * c β ^ p = 0 → ∀ β, c β = 0) :
    maximalIdeal C = ⊥ := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hle : maximalIdeal C ≤ maximalIdeal C • maximalIdeal C := by
    intro f hf
    obtain ⟨c, hc⟩ := hgen f
    have h0 : ∑ β, (∏ i, residue C (W i) ^ (β i : ℕ)) * residue C (c β) ^ p = 0 := by
      have := (residue_eq_zero_iff f).2 hf
      rw [hc] at this
      simpa [map_sum, map_mul, map_prod, map_pow] using this
    have hcm : ∀ β, c β ∈ maximalIdeal C := fun β =>
      (residue_eq_zero_iff _).1 (hind (fun β => residue C (c β)) h0 β)
    rw [hc, smul_eq_mul]
    refine Ideal.sum_mem _ fun β _ => Ideal.mul_mem_left _ _ ?_
    have : c β ^ p = c β * (c β * c β ^ (p - 2)) := by
      rw [← pow_succ', ← pow_succ']; congr 1; omega
    rw [this]
    exact Ideal.mul_mem_mul (hcm β) (Ideal.mul_mem_right _ _ (hcm β))
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
    (IsNoetherian.noetherian _) hle (maximalIdeal_le_jacobson ⊥)

variable {p : ℕ} [hp : Fact p.Prime]

theorem charP_quotient {R : Type*} [CommRing R] [CharP R p] (J : Ideal R) (hJ : J ≠ ⊤) : CharP (R ⧸ J) p := by
  refine CharP.quotient' p J (fun x hx => ?_)
  by_contra h
  have hpx : ¬ (p ∣ x) := fun hd => h ((CharP.cast_eq_zero_iff R p x).2 hd)
  have hz : (x : ZMod p) ≠ 0 := fun h0 => hpx ((ZMod.natCast_eq_zero_iff x p).1 h0)
  have hu : IsUnit (x : R) := by
    have := (isUnit_iff_ne_zero.2 hz).map (ZMod.castHom (dvd_refl p) R)
    simpa using this
  exact hJ (Ideal.eq_top_of_isUnit_mem _ hx hu)

theorem map_pMonomial {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → R) (I : ι → Fin p) : f (pMonomial p t I) = pMonomial p (fun i => f (t i)) I := by
  simp [pMonomial, map_prod, map_pow]

theorem map_sum_pMonomial_mul_pow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → R) (a : (ι → Fin p) → R) :
    f (∑ I, pMonomial p t I * a I ^ p) = ∑ I, pMonomial p (fun i => f (t i)) I * f (a I) ^ p := by
  simp only [map_sum, map_mul, map_pow, map_pMonomial]

theorem exists_subset_pMonomial_basis_mod_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CharP R p]
    {ι : Type} [Fintype ι] [DecidableEq ι] (I : Ideal R) (hI : I ≤ maximalIdeal R) (z : ι → R)
    (hgen : ∀ f : R, ∃ a : (ι → Fin p) → R, f - ∑ J, pMonomial p z J * a J ^ p ∈ I) :
    ∃ (s : Finset ι) (b : ι → (s → Fin p) → R),
      (∀ f : R, ∃ a : (s → Fin p) → R, f - ∑ J, pMonomial p (fun i : s => z i) J * a J ^ p ∈ maximalIdeal R) ∧
      (∀ a : (s → Fin p) → R, ∑ J, pMonomial p (fun i : s => z i) J * a J ^ p ∈ maximalIdeal R →
        ∀ J, a J ∈ maximalIdeal R) ∧
      (∀ j, z j - ∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p ∈ maximalIdeal R) ∧
      maximalIdeal R ≤ I ⊔ Ideal.span (Set.range fun j : {j // j ∉ s} =>
        z j - ∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p) := by
  classical
  have : CharP (ResidueField R) p := charP_quotient (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top
  have hgenκ : ∀ x : ResidueField R, ∃ a : (ι → Fin p) → ResidueField R,
      x = ∑ J, pMonomial p (fun i => residue R (z i)) J * a J ^ p := by
    intro x
    obtain ⟨f, rfl⟩ := residue_surjective x
    obtain ⟨a, ha⟩ := hgen f
    refine ⟨fun J => residue R (a J), ?_⟩
    rw [← map_sum_pMonomial_mul_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hI ha
  obtain ⟨s, hind, hgs⟩ := exists_isPIndependent_subfamily_spanning (p := p) (fun i => residue R (z i)) hgenκ
  have resgen : ∀ f : R, ∃ a : (s → Fin p) → R,
      f - ∑ J, pMonomial p (fun i : s => z i) J * a J ^ p ∈ maximalIdeal R := by
    intro f
    obtain ⟨a, ha⟩ := hgs (residue R f)
    refine ⟨fun J => (residue_surjective (a J)).choose, ?_⟩
    rw [← residue_eq_zero_iff, map_sub, map_sum_pMonomial_mul_pow, sub_eq_zero, ha]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [(residue_surjective (a J)).choose_spec]
  have resind : ∀ a : (s → Fin p) → R, ∑ J, pMonomial p (fun i : s => z i) J * a J ^ p ∈ maximalIdeal R →
      ∀ J, a J ∈ maximalIdeal R := by
    intro a ha J
    rw [← residue_eq_zero_iff] at ha ⊢
    rw [map_sum_pMonomial_mul_pow] at ha
    exact hind (fun J => residue R (a J)) ha J
  let b : ι → (s → Fin p) → R := fun j => (resgen (z j)).choose
  have hb : ∀ j, z j - ∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p ∈ maximalIdeal R :=
    fun j => (resgen (z j)).choose_spec
  refine ⟨s, b, resgen, resind, hb, ?_⟩
  set Y : Set R := Set.range fun j : {j // j ∉ s} => z j - ∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p
  set JJ : Ideal R := I ⊔ Ideal.span Y with hJJ
  have hJm : JJ ≤ maximalIdeal R := sup_le hI (Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hb j))
  have hJtop : JJ ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (h ▸ hJm))
  have : Nontrivial (R ⧸ JJ) := Ideal.Quotient.nontrivial_iff.2 hJtop
  have : IsLocalRing (R ⧸ JJ) := IsLocalRing.of_surjective' (Ideal.Quotient.mk JJ) Ideal.Quotient.mk_surjective
  have : CharP (R ⧸ JJ) p := charP_quotient JJ hJtop
  have mC : ∀ x : R, Ideal.Quotient.mk JJ x ∈ maximalIdeal (R ⧸ JJ) ↔ x ∈ maximalIdeal R := by
    intro x
    constructor
    · intro h
      by_contra hx
      have hu : IsUnit x := by
        by_contra h'; exact hx ((mem_maximalIdeal x).2 h')
      exact (mem_maximalIdeal _).1 h (hu.map _)
    · intro hx
      rw [mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ JJ)ˣ).1
      have h1 : Ideal.Quotient.mk JJ (x * y) = 1 := by
        rw [map_mul, ← hu, hy]; exact u.mul_inv
      have h2 : x * y - 1 ∈ JJ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]
      have h3 : (1 : R) ∈ maximalIdeal R := by
        have := (maximalIdeal R).sub_mem ((maximalIdeal R).mul_mem_right y hx) (hJm h2)
        simpa using this
      exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h3)
  let d := Fintype.card s
  let eq : s ≃ Fin d := Fintype.equivFin s
  let WR : Fin d → R := fun k => z (eq.symm k)
  let W : Fin d → R ⧸ JJ := fun k => Ideal.Quotient.mk JJ (WR k)
  have hWR : (fun i : s => z i) ∘ eq.symm = WR := rfl
  let S : Subring (R ⧸ JJ) := Subring.closure (Set.range (fun x : R ⧸ JJ => x ^ p) ∪ Set.range W)
  have hzS : ∀ j, Ideal.Quotient.mk JJ (z j) ∈ S := by
    intro j
    by_cases hj : j ∈ s
    · refine Subring.subset_closure (Or.inr ⟨eq ⟨j, hj⟩, ?_⟩)
      simp [W, WR]
    · have hmem : z j - ∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p ∈ JJ :=
        Ideal.mem_sup_right (Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩)
      have e1 : Ideal.Quotient.mk JJ (z j) =
          Ideal.Quotient.mk JJ (∑ J, pMonomial p (fun i : s => z i) J * b j J ^ p) := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
      rw [e1, map_sum_pMonomial_mul_pow]
      refine mem_subring_of_mem_pMonomialSumSet _ S (fun i => Subring.subset_closure (Or.inr ⟨eq i, ?_⟩))
        (fun c => Subring.subset_closure (Or.inl ⟨c, rfl⟩)) ⟨_, rfl⟩
      simp [W, WR]
  have hgenC : ∀ f : R ⧸ JJ, ∃ c : (Fin d → Fin p) → R ⧸ JJ,
      f = ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ p := by
    intro f
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
    obtain ⟨a, ha⟩ := hgen g
    have e1 : Ideal.Quotient.mk JJ g = Ideal.Quotient.mk JJ (∑ J, pMonomial p z J * a J ^ p) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_sup_left ha
    have hS : Ideal.Quotient.mk JJ g ∈ S := by
      rw [e1, map_sum_pMonomial_mul_pow]
      exact mem_subring_of_mem_pMonomialSumSet _ S hzS (fun c => Subring.subset_closure (Or.inl ⟨c, rfl⟩)) ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := subring_closure_subset_pMonomialSumSet W hS
    exact ⟨c, hc⟩
  have hindC : ∀ c : (Fin d → Fin p) → ResidueField (R ⧸ JJ),
      ∑ β, (∏ i, residue (R ⧸ JJ) (W i) ^ (β i : ℕ)) * c β ^ p = 0 → ∀ β, c β = 0 := by
    intro c hc β
    let r : (Fin d → Fin p) → R := fun β =>
      (Ideal.Quotient.mk_surjective (residue_surjective (c β)).choose).choose
    have hr : ∀ β, residue (R ⧸ JJ) (Ideal.Quotient.mk JJ (r β)) = c β := fun β => by
      simp only [r]
      rw [(Ideal.Quotient.mk_surjective (residue_surjective (c β)).choose).choose_spec,
        (residue_surjective (c β)).choose_spec]
    have h0 : residue (R ⧸ JJ) (Ideal.Quotient.mk JJ (∑ β, pMonomial p WR β * r β ^ p)) = 0 := by
      rw [map_sum_pMonomial_mul_pow, map_sum_pMonomial_mul_pow]
      simp only [hr]
      exact hc
    rw [residue_eq_zero_iff, mC, ← hWR, sum_pMonomial_comp_equiv] at h0
    have h1 := resind _ h0 (fun i => β (eq i))
    simp only [Equiv.apply_symm_apply] at h1
    rw [← hr β, residue_eq_zero_iff, mC]
    exact h1
  have hbot := maximalIdeal_eq_bot_of_isPIndependent_residue (C := R ⧸ JJ) p d W hgenC hindC
  intro x hx
  rw [← mC, hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
  exact hx

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PIndependentReparametrization
