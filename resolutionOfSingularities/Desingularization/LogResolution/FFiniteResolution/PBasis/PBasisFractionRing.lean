import Mathlib
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePIndependence
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence

open IsLocalRing

universe u

theorem isPBasis_of_isPIndependent_of_forall_exists_sum {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → R) (hi : IsPIndependent p t)
    (hs : ∀ f : R, ∃ a : (ι → Fin p) → R, f = ∑ I, pMonomial p t I * a I ^ p) : IsPBasis p t := by
  intro f
  obtain ⟨a, ha⟩ := hs f
  refine ⟨a, ha, fun b hb => ?_⟩
  funext I
  have h0 : ∑ I, pMonomial p t I * (b I - a I) ^ p = 0 := by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← hb, ← ha, sub_self]
  exact sub_eq_zero.mp (hi _ h0 I)

theorem isPBasisRegularParamsAppendResidueLift {p : ℕ} [hp : Fact p.Prime] : IsPBasisRegularParamsAppendResidueLift.{u} p := by
  intro R _ _ hreg hF d m u W hspan hdim hW
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hResiduePIndep : IsResiduePIndependent p W := by
    intro a ha J
    have h0 : residue R (∑ J, pMonomial p W J * a J ^ p) = 0 := (residue_eq_zero_iff _).mpr ha
    rw [map_sum] at h0
    simp only [map_mul, map_pow, map_pMonomial] at h0
    have hu := (hW 0).unique (y₁ := fun J => residue R (a J)) (y₂ := fun _ => 0) h0.symm
      (by simp [zero_pow hp0])
    exact (residue_eq_zero_iff _).mp (congrFun hu J)
  have hRS : IsResiduePSpanning p W := by
    intro f
    obtain ⟨c, hc, -⟩ := hW (residue R f)
    choose a ha using fun J => IsLocalRing.residue_surjective (R := R) (c J)
    refine ⟨a, ?_⟩
    rw [← residue_eq_zero_iff, map_sub, map_sum]
    simp only [map_mul, map_pow, map_pMonomial, ha]
    rw [← hc, sub_self]
  have hind := isPIndependent_sum_elim_of_isResiduePIndependent d R hdim u hspan W hResiduePIndep
  have hsp := exists_eq_sum_pMonomial_of_sub_mem_span_pow hF (Sum.elim u W) u (fun k => hspan ▸ Ideal.subset_span ⟨k, rfl⟩)
    (exists_sub_sum_pMonomial_sum_elim_mem_span_pow d R u hspan W hRS)
  have hfa : Fin.append u W = Sum.elim u W ∘ finSumFinEquiv.symm := by
    funext i
    cases i using Fin.addCases <;> simp
  rw [hfa]
  have hsp0 : ∀ f : R, ∃ a : (Fin d ⊕ Fin m → Fin p) → R,
      f - ∑ I, pMonomial p (Sum.elim u W) I * a I ^ p ∈ (⊥ : Ideal R) := by
    intro f
    obtain ⟨a, ha⟩ := hsp f
    exact ⟨a, by rw [← ha, sub_self]; exact zero_mem _⟩
  refine isPBasis_of_isPIndependent_of_forall_exists_sum _ (isPIndependent_comp_equiv _ hind) (fun f => ?_)
  obtain ⟨a, ha⟩ := exists_sub_sum_pMonomial_comp_equiv_mem finSumFinEquiv.symm hsp0 f
  exact ⟨a, (sub_eq_zero.mp ((Submodule.mem_bot R).mp ha))⟩

theorem isPBasis_algebraMap_fractionRing {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [IsDomain R] [CharP R p]
    {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) (ht : IsPBasis p t) :
    IsPBasis p (algebraMap R (FractionRing R) ∘ t) := by
  classical
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hmap : ∀ (a : (ι → Fin p) → R), algebraMap R (FractionRing R) (∑ I, pMonomial p t I * a I ^ p) =
      ∑ I, pMonomial p (algebraMap R (FractionRing R) ∘ t) I * (algebraMap R (FractionRing R) (a I)) ^ p := by
    intro a
    rw [map_sum]
    simp only [map_mul, map_pow, map_pMonomial]
  have hind : IsPIndependent p (algebraMap R (FractionRing R) ∘ t) := by
    intro g hg I
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ g
    choose c hc using fun J => hb J (Finset.mem_univ J)
    have hb0 : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    have hsum : algebraMap R (FractionRing R) (∑ J, pMonomial p t J * c J ^ p) = 0 := by
      rw [hmap]
      simp only [hc, Algebra.smul_def, mul_pow]
      calc ∑ J, pMonomial p (algebraMap R (FractionRing R) ∘ t) J * (algebraMap R (FractionRing R) (b : R) ^ p * g J ^ p)
          = algebraMap R (FractionRing R) (b : R) ^ p * ∑ J, pMonomial p (algebraMap R (FractionRing R) ∘ t) J * g J ^ p := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = 0 := by rw [hg, mul_zero]
    rw [show (0 : FractionRing R) = algebraMap R (FractionRing R) 0 from (map_zero _).symm] at hsum
    have h0 := (ht 0).unique (y₁ := c) (y₂ := fun _ => 0)
      (IsFractionRing.injective R (FractionRing R) hsum).symm (by simp [zero_pow (by omega : p ≠ 0)])
    have hcI : algebraMap R (FractionRing R) (c I) = 0 := by rw [congrFun h0 I, map_zero]
    rw [hc I, Algebra.smul_def] at hcI
    have hbK : algebraMap R (FractionRing R) (b : R) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hb0
    exact (mul_eq_zero.mp hcI).resolve_left hbK
  intro f
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) f
  obtain ⟨c, hc, -⟩ := ht (a * (b : R) ^ (p - 1))
  have hex : IsLocalization.mk' (FractionRing R) a b = ∑ I, pMonomial p (algebraMap R (FractionRing R) ∘ t) I *
      (fun I => IsLocalization.mk' (FractionRing R) (c I) b) I ^ p := by
    have hbK : algebraMap R (FractionRing R) (b : R) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr (nonZeroDivisors.coe_ne_zero b)
    have key : ∀ r : R, IsLocalization.mk' (FractionRing R) r b = algebraMap R (FractionRing R) r / algebraMap R (FractionRing R) (b : R) := by
      intro r; rw [IsFractionRing.mk'_eq_div]
    simp only [key, div_pow]
    have e1 : algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) (b : R) =
        algebraMap R (FractionRing R) (a * (b : R) ^ (p - 1)) / algebraMap R (FractionRing R) (b : R) ^ p := by
      rw [map_mul, map_pow, div_eq_div_iff hbK (pow_ne_zero _ hbK), mul_assoc, ← pow_succ,
        Nat.sub_add_cancel hp1]
    rw [e1, hc, hmap, Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => by rw [mul_div_assoc])
  refine ⟨_, hex, fun y hy => ?_⟩
  have : CharP (FractionRing R) p := charP_of_injective_algebraMap (IsFractionRing.injective R _) p
  funext I
  have h0 : ∑ J, pMonomial p (algebraMap R (FractionRing R) ∘ t) J *
      (y J - IsLocalization.mk' (FractionRing R) (c J) b) ^ p = 0 := by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← hy, ← hex, sub_self]
  exact sub_eq_zero.mp (hind _ h0 I)

theorem isPBasisFractionRing {p : ℕ} [Fact p.Prime] : IsPBasisFractionRing.{u} p := by
  intro R _ _ _ ι _ _ t ht
  exact isPBasis_algebraMap_fractionRing t ht

theorem pDegreeFractionRingRegularLocal {p : ℕ} [Fact p.Prime] : PDegreeFractionRingRegularLocal.{u} p := by
  intro R _ _ _ hreg hF d m hdim hk
  obtain ⟨tk, htk⟩ := hk
  have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  have hsf : (maximalIdeal R).spanFinrank = d := by
    have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hdim] at this
    exact_mod_cast this
  have hsd : Fintype.card s = d := by rw [Fintype.card_coe, hcard, hsf]
  set e := Fintype.equivFinOfCardEq hsd
  set u : Fin d → R := fun i => ((e.symm i : s) : R) with hudef
  have hr : Set.range u = (s : Set R) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp [hudef]⟩
  have hu : Ideal.span (Set.range u) = maximalIdeal R := by
    rw [hr]; exact hspan
  choose W hW using fun i => IsLocalRing.residue_surjective (R := R) (tk i)
  have hWk : residue R ∘ W = tk := funext hW
  have hb := isPBasisRegularParamsAppendResidueLift R hreg hF d m u W hu hdim (hWk ▸ htk)
  exact ⟨_, isPBasis_algebraMap_fractionRing _ hb⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence
