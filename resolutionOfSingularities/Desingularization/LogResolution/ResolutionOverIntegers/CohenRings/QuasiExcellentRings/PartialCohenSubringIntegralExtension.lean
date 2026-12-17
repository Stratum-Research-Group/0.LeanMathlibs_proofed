import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.PartialCohenSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.IsAdjoinRoot
open IsLocalRing Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsCohenRing

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

variable {p : ℕ} {Ω : Type u} [Field Ω] {κ : Type u} [Field κ] {B : Set κ}

theorem PartialCohenSubring.exists_ge_residueMap_eq_of_isIntegral [Fact p.Prime] [CharP κ p] [CharZero Ω] [IsAlgClosed Ω] (a : PartialCohenSubring p Ω κ B) (α : κ)
    (hα : IsIntegral a.residueSubfield α) : ∃ b : PartialCohenSubring p Ω κ B, a ≤ b ∧ ∃ x ∈ b.S, b.ι x = α := by
  classical
  have hp0 : ((p : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  letI : IsDiscreteValuationRing a.S := a.isDiscreteValuationRing_subring
  letI : Algebra a.S κ := a.toRingHom.toAlgebra
  let ιk : a.S →+* a.residueSubfield := a.toRingHom.codRestrict a.residueSubfield (fun x => (a.mem_residueSubfield _).2 ⟨x, rfl⟩)
  have hιks : Function.Surjective ιk := by
    rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := (a.mem_residueSubfield z).1 hz
    exact ⟨x, rfl⟩
  have hev : ∀ g : a.S[X], aeval α g = aeval α (g.map ιk) := by
    intro g
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  have hfbm : (minpoly a.residueSubfield α).Monic := minpoly.monic hα
  have hfbi : Irreducible (minpoly a.residueSubfield α) := minpoly.irreducible hα
  have hfba : aeval α (minpoly a.residueSubfield α) = 0 := minpoly.aeval a.residueSubfield α
  obtain ⟨f, hfmap, hfdeg, hfm⟩ :=
    lifts_and_natDegree_eq_and_monic (mem_lifts _ |>.2 (map_surjective ιk hιks _)) hfbm
  have hfdeg0 : f.degree ≠ 0 := by
    have := minpoly.natDegree_pos hα
    intro h
    rw [degree_eq_natDegree hfm.ne_zero] at h
    norm_cast at h
    omega
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective Ω
    (fun x y h => Subtype.ext h : Function.Injective (algebraMap a.S Ω)) f hfdeg0
  have hβi : IsIntegral a.S β := ⟨f, hfm, by rw [← aeval_def]; exact hβ⟩
  have hmm : (minpoly a.S β).Monic := minpoly.monic hβi
  have hmdvd : minpoly a.S β ∣ f := minpoly.isIntegrallyClosed_dvd hβi hβ
  have hmap : (minpoly a.S β).map ιk = minpoly a.residueSubfield α := by
    obtain ⟨q, hq⟩ := hmdvd
    have h1 : minpoly a.residueSubfield α = (minpoly a.S β).map ιk * q.map ιk := by
      rw [← hfmap, hq, Polynomial.map_mul]
    rcases hfbi.isUnit_or_isUnit h1 with h | h
    · exfalso
      have := natDegree_eq_zero_of_isUnit h
      rw [hmm.natDegree_map] at this
      exact (minpoly.natDegree_pos hβi).ne' this
    · exact eq_of_monic_of_associated (hmm.map _) hfbm ⟨h.unit, by rw [IsUnit.unit_spec]; exact h1.symm⟩
  have hdeg : (minpoly a.S β).natDegree = (minpoly a.residueSubfield α).natDegree := by
    rw [← hmap, hmm.natDegree_map]
  let A : Subalgebra a.S Ω := Algebra.adjoin a.S ({β} : Set Ω)
  have hβA : β ∈ A := Algebra.subset_adjoin rfl
  let pb := Algebra.adjoin.powerBasis' hβi
  have hgen : pb.gen = ⟨β, hβA⟩ := Algebra.adjoin.powerBasis'_gen hβi
  have hmgen : minpoly a.S pb.gen = minpoly a.S β := (Algebra.adjoin.powerBasis'_minpoly_gen hβi).symm
  have hαm : aeval α (minpoly a.S pb.gen) = 0 := by rw [hmgen, hev, hmap]; exact hfba
  let ψ := pb.lift α hαm
  have hψgen : ψ ⟨β, hβA⟩ = α := by rw [← hgen]; exact pb.lift_gen α hαm
  have hmemA : ∀ g : a.S[X], aeval β g ∈ A := fun g => by
    show aeval β g ∈ Algebra.adjoin a.S ({β} : Set Ω)
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨g, rfl⟩
  have hψev : ∀ g : a.S[X], ψ ⟨aeval β g, hmemA g⟩ = aeval α g := by
    intro g
    have : (⟨aeval β g, hmemA g⟩ : A) = aeval (⟨β, hβA⟩ : A) g :=
      Subtype.ext (aeval_subalgebra_coe g A ⟨β, hβA⟩).symm
    rw [this, ← Polynomial.aeval_algHom_apply, hψgen]
  have hm1 : minpoly a.S β ≠ 1 := by
    intro h
    have := minpoly.natDegree_pos hβi
    rw [h, natDegree_one] at this
    omega
  have hrep : ∀ y ∈ A, ∃ g : a.S[X], g.natDegree < (minpoly a.S β).natDegree ∧ aeval β g = y := by
    intro y hy
    have hy' : y ∈ Algebra.adjoin a.S ({β} : Set Ω) := hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).1 hy'
    exact ⟨g %ₘ minpoly a.S β, natDegree_modByMonic_lt g hmm hm1,
      aeval_modByMonic_eq_self_of_root (minpoly.aeval a.S β)⟩
  have hkill : ∀ g : a.S[X], g.natDegree < (minpoly a.S β).natDegree → aeval α g = 0 →
      ∀ i, a.ι (g.coeff i) = 0 := by
    intro g hg h0 i
    have hgb : g.map ιk = 0 := by
      by_contra hne
      have h1 := minpoly.degree_le_of_ne_zero a.residueSubfield α hne (by rw [← hev]; exact h0)
      have h2 : (g.map ιk).natDegree < (minpoly a.residueSubfield α).natDegree :=
        natDegree_map_le.trans_lt (lt_of_lt_of_eq hg hdeg)
      rw [degree_eq_natDegree hfbm.ne_zero, degree_eq_natDegree hne] at h1
      norm_cast at h1
      omega
    have := congrArg (fun q => q.coeff i) hgb
    simp only [coeff_map, coeff_zero] at this
    exact congrArg Subtype.val this
  let ι' : Ω → κ := fun x => if h : x ∈ A then ψ ⟨x, h⟩ else 0
  have hι' : ∀ x (h : x ∈ A), ι' x = ψ ⟨x, h⟩ := fun x h => dif_pos h
  have hι'ev : ∀ g : a.S[X], ι' (aeval β g) = aeval α g := fun g => by rw [hι' _ (hmemA g), hψev]
  have haA : ∀ x ∈ a.S, x ∈ A := fun x hx => A.algebraMap_mem (⟨x, hx⟩ : a.S)
  have hι'a : ∀ x ∈ a.S, ι' x = a.ι x := by
    intro x hx
    rw [hι' x (haA x hx)]
    have : (⟨x, haA x hx⟩ : A) = algebraMap a.S A ⟨x, hx⟩ := rfl
    rw [this, AlgHom.commutes]
    rfl
  have hdivp : ∀ y ∈ A, ι' y = 0 → y / (p : Ω) ∈ A := by
    intro y hy h0
    obtain ⟨g, hg, rfl⟩ := hrep y hy
    rw [hι'ev] at h0
    have hk := hkill g hg h0
    rw [aeval_eq_sum_range, Finset.sum_div]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    have : g.coeff i • β ^ i / (p : Ω) = ((g.coeff i : Ω) / p) * β ^ i := by
      rw [Algebra.smul_def]
      show (g.coeff i : Ω) * β ^ i / p = _
      ring
    rw [this]
    exact A.mul_mem (haA _ (a.divp _ (g.coeff i).2 (hk i))) (A.pow_mem hβA i)
  have hinv : ∀ y ∈ A, ι' y ≠ 0 → y⁻¹ ∈ A := by
    intro y hy hne
    obtain ⟨g, -, rfl⟩ := hrep y hy
    rw [hι'ev, hev] at hne
    have hnd : ¬ minpoly a.residueSubfield α ∣ g.map ιk := fun ⟨r, hr⟩ => hne (by rw [hr, map_mul, hfba, zero_mul])
    obtain ⟨u, w, huw⟩ := (hfbi.coprime_iff_not_dvd).2 hnd
    obtain ⟨w', rfl⟩ := map_surjective ιk hιks w
    have hz : aeval β w' ∈ A := hmemA w'
    have hyz : ι' (aeval β (g * w' - 1)) = 0 := by
      have h1 : g.map ιk * w'.map ιk = 1 - u * minpoly a.residueSubfield α := by rw [← huw]; ring
      rw [hι'ev, hev, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, h1, map_sub, map_sub,
        map_mul, hfba, mul_zero, sub_zero, sub_self]
    have ht := hdivp _ (hmemA _) hyz
    by_contra hyinv
    have hnu : ¬ IsUnit (⟨aeval β g, hy⟩ : A) := by
      rintro ⟨v, hv⟩
      apply hyinv
      have h1 := congrArg Subtype.val v.mul_inv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one, hv] at h1
      rw [inv_eq_of_mul_eq_one_right h1]
      exact ((v⁻¹ : Aˣ) : A).2
    obtain ⟨M, hM, hyM⟩ := Ideal.exists_le_maximal (Ideal.span {(⟨aeval β g, hy⟩ : A)})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have hfin : Module.Finite a.S A := pb.finite
    have hcM : (M.comap (algebraMap a.S A)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal M
    have hpM : ((p : ℕ) : A) ∈ M := by
      have h1 : M.comap (algebraMap a.S A) = maximalIdeal a.S := IsLocalRing.eq_maximalIdeal hcM
      have h2 : ((p : ℕ) : a.S) ∈ maximalIdeal a.S :=
        (IsLocalRing.mem_maximalIdeal _).2 a.irreducible_natCast_prime.not_isUnit
      rw [← h1, Ideal.mem_comap, map_natCast] at h2
      exact h2
    have hyM' : (⟨aeval β g, hy⟩ : A) ∈ M := hyM (Ideal.mem_span_singleton_self _)
    have heq : (⟨aeval β g, hy⟩ : A) * ⟨aeval β w', hz⟩ - ((p : ℕ) : A) * ⟨_, ht⟩ = 1 := by
      apply Subtype.ext
      simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubringClass.coe_natCast,
        OneMemClass.coe_one, map_sub, map_mul, map_one]
      field_simp
      ring
    apply hM.ne_top
    rw [Ideal.eq_top_iff_one, ← heq]
    exact M.sub_mem (M.mul_mem_right _ hyM') (M.mul_mem_right _ hpM)
  have hψp : ψ ((p : ℕ) : A) = 0 := by rw [map_natCast, CharP.cast_eq_zero κ p]
  have hI : Ideal.span {((p : ℕ) : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨v, hv⟩
    have h1 := congrArg ψ v.mul_inv
    rw [map_mul, hv, map_one, hψp, zero_mul] at h1
    exact zero_ne_one h1
  have hfin : Module.Finite a.S A := pb.finite
  have : IsNoetherianRing A := IsNoetherianRing.of_finite a.S A
  have hKrull := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {((p : ℕ) : A)}) hI
  have hsep : ∀ x ∈ A, x ≠ 0 → ∃ n : ℕ, x / (p : Ω) ^ n ∈ A ∧ ι' (x / (p : Ω) ^ n) ≠ 0 := by
    intro x hx hx0
    have hex : ∃ n : ℕ, (⟨x, hx⟩ : A) ∉ Ideal.span {((p : ℕ) : A)} ^ n := by
      by_contra h
      push Not at h
      apply hx0
      have : (⟨x, hx⟩ : A) ∈ (⊥ : Ideal A) := hKrull ▸ Ideal.mem_iInf.2 h
      exact congrArg Subtype.val ((Ideal.mem_bot).1 this)
    have hn : (⟨x, hx⟩ : A) ∉ Ideal.span {((p : ℕ) : A)} ^ Nat.find hex := Nat.find_spec hex
    have hn0 : Nat.find hex ≠ 0 := by
      intro h0; apply hn; rw [h0, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hxk : (⟨x, hx⟩ : A) ∈ Ideal.span {((p : ℕ) : A)} ^ k := by
      have := Nat.find_min hex (show k < Nat.find hex by omega)
      push Not at this; exact this
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hxk
    obtain ⟨v, hv⟩ := hxk
    have hv' : (v : Ω) = x / (p : Ω) ^ k := by
      have := congrArg Subtype.val hv
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast] at this
      rw [← this]; field_simp
    refine ⟨k, hv' ▸ v.2, ?_⟩
    rw [← hv']
    intro h0
    apply hn
    have hvp := hdivp _ v.2 h0
    rw [hk, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    refine ⟨⟨_, hvp⟩, Subtype.ext ?_⟩
    have := congrArg Subtype.val hv
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast] at this ⊢
    rw [← this]
    field_simp
    rw [Nat.succ_eq_add_one, pow_succ]
    ring
  refine ⟨{ S := A.toSubring
            ι := ι'
            one := by rw [hι' 1 A.one_mem]; exact map_one ψ
            add := fun x hx y hy => by
              rw [hι' _ (A.add_mem hx hy), hι' x hx, hι' y hy, ← map_add]; rfl
            mul := fun x hx y hy => by
              rw [hι' _ (A.mul_mem hx hy), hι' x hx, hι' y hy, ← map_mul]; rfl
            inv := hinv
            divp := hdivp
            sep := hsep
            base := fun b hb => by
              obtain ⟨x, hx, hxb⟩ := a.base b hb
              exact ⟨x, haA x hx, by rw [hι'a x hx, hxb]⟩ },
    ⟨fun x hx => haA x hx, fun x hx => hι'a x hx⟩, β, hβA, ?_⟩
  show ι' β = α
  rw [hι' β hβA, hψgen]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsCohenRing
