import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Excellent.JacobianSeriesAlgebra
import LargeCharacteristic.Excellent.DimensionInequality
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.Invariant.SepParamFinite
import LargeCharacteristic.PowerSeriesComplete

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

variable {κ : Type u} [Field κ]

def jacobianSeriesNormal_IsSub (p : ℕ) (F : Subfield κ) {n : ℕ} (a : MvPowerSeries (Fin n) κ) :
    Prop :=
  ∀ α, MvPowerSeries.coeff α a ∈ F ∧ (MvPowerSeries.coeff α a ≠ 0 → ∀ i, p ∣ α i)

theorem jacobianSeriesNormal_mem_sub_iff {p : ℕ} {F : Subfield κ} {n m : ℕ}
    {f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)} :
    f ∈ jacobianSeries_sub p F n m ↔ ∀ β, (MvPolynomial.coeff β f ≠ 0 → ∀ j, p ∣ β j) ∧
      jacobianSeriesNormal_IsSub p F (MvPolynomial.coeff β f) :=
  Iff.rfl

theorem jacobianSeriesNormal_isSub_pow {p : ℕ} [Fact p.Prime] [CharP κ p] (F : Subfield κ)
    (hF : ∀ c : κ, c ^ p ∈ F) {n : ℕ} (a : MvPowerSeries (Fin n) κ) :
    jacobianSeriesNormal_IsSub p F (a ^ p) := by
  have h := jacobianSeriesNormal_mem_sub_iff.1 (jacobianSeries_pow_mem_sub F hF n 0 (MvPolynomial.C a))
  have h0 := (h 0).2
  rwa [← map_pow, MvPolynomial.coeff_zero_C] at h0

theorem jacobianSeriesNormal_subst_isSub {p : ℕ} [Fact p.Prime] [CharP κ p] (F : Subfield κ)
    (hF : ∀ c : κ, c ^ p ∈ F) {n n' : ℕ} (T : Fin n' → MvPowerSeries (Fin n) κ)
    (hT : ∀ i, MvPowerSeries.constantCoeff (T i) = 0) (a : MvPowerSeries (Fin n') κ)
    (ha : jacobianSeriesNormal_IsSub p F a) :
    jacobianSeriesNormal_IsSub p F (MvPowerSeries.subst T a) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro γ
  rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hT)]
  have hterm : ∀ d : Fin n' →₀ ℕ,
      MvPowerSeries.coeff d a • MvPowerSeries.coeff γ (d.prod fun s e => T s ^ e) ∈ F ∧
        (MvPowerSeries.coeff d a • MvPowerSeries.coeff γ (d.prod fun s e => T s ^ e) ≠ 0 →
          ∀ i, p ∣ γ i) := by
    intro d
    by_cases hd : MvPowerSeries.coeff d a = 0
    · rw [hd, zero_smul]
      exact ⟨F.zero_mem, fun h => absurd rfl h⟩
    have hdiv := (ha d).2 hd
    set d' : Fin n' →₀ ℕ := Finsupp.mapRange (fun k => k / p) (Nat.zero_div p) d with hd'
    have hprod : (d.prod fun s e => T s ^ e) = (d'.prod fun s e => T s ^ e) ^ p := by
      rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _), Finsupp.prod_fintype _ _ (fun s => pow_zero _),
        ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [← pow_mul, hd', Finsupp.mapRange_apply, Nat.div_mul_cancel (hdiv s)]
    have hq := jacobianSeriesNormal_isSub_pow F hF (d'.prod fun s e => T s ^ e) γ
    rw [hprod, smul_eq_mul]
    refine ⟨F.mul_mem (ha d).1 hq.1, fun h => hq.2 (right_ne_zero_of_mul h)⟩
  by_cases hγ : ∀ i, p ∣ γ i
  · refine ⟨?_, fun _ => hγ⟩
    rw [finsum_def]
    split_ifs with hfin
    · exact F.sum_mem fun d _ => (hterm d).1
    · exact F.zero_mem
  · have hzero : ∀ d : Fin n' →₀ ℕ,
        MvPowerSeries.coeff d a • MvPowerSeries.coeff γ (d.prod fun s e => T s ^ e) = 0 :=
      fun d => by
        by_contra h
        exact hγ ((hterm d).2 h)
    simp only [hzero, finsum_zero]
    exact ⟨F.zero_mem, fun h => absurd rfl h⟩

def jacobianSeriesNormal_map {n n' m e : ℕ} (T : Fin n' → MvPowerSeries (Fin n) κ)
    (hT : ∀ i, MvPowerSeries.constantCoeff (T i) = 0) (ξ : Fin e → Fin m) :
    MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ) →+*
      MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) :=
  (MvPolynomial.rename ξ).toRingHom.comp (MvPolynomial.map (MvPowerSeries.substAlgHom (R := κ)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hT)).toRingHom)

theorem jacobianSeriesNormal_map_sub {p : ℕ} [Fact p.Prime] [CharP κ p] (F : Subfield κ)
    (hF : ∀ c : κ, c ^ p ∈ F) {n n' m e : ℕ} (T : Fin n' → MvPowerSeries (Fin n) κ)
    (hT : ∀ i, MvPowerSeries.constantCoeff (T i) = 0) (ξ : Fin e → Fin m)
    (hξ : Function.Injective ξ) (z : MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ))
    (hz : z ∈ jacobianSeries_sub p F n' e) :
    jacobianSeriesNormal_map T hT ξ z ∈ jacobianSeries_sub p F n m := by
  classical
  show MvPolynomial.rename ξ (MvPolynomial.map (MvPowerSeries.substAlgHom (R := κ)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hT)).toRingHom z) ∈ _
  set g := MvPolynomial.map (MvPowerSeries.substAlgHom (R := κ)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero hT)).toRingHom z with hg
  have hgc : ∀ β', jacobianSeriesNormal_IsSub p F (MvPolynomial.coeff β' g) ∧
      (MvPolynomial.coeff β' g ≠ 0 → ∀ j, p ∣ β' j) := by
    intro β'
    have hz' := (jacobianSeriesNormal_mem_sub_iff.1 hz) β'
    rw [hg, MvPolynomial.coeff_map]
    refine ⟨?_, fun h => hz'.1 fun h0 => h (by rw [h0, map_zero])⟩
    have h1 := jacobianSeriesNormal_subst_isSub F hF T hT _ hz'.2
    rwa [← MvPowerSeries.coe_substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hT)] at h1
  rw [jacobianSeriesNormal_mem_sub_iff]
  intro β
  by_cases h : ∃ u ∈ g.support, Finsupp.mapDomain ξ u = β
  · obtain ⟨u, -, rfl⟩ := h
    rw [MvPolynomial.coeff_rename_mapDomain ξ hξ]
    refine ⟨fun h j => ?_, (hgc u).1⟩
    have hu := (hgc u).2 h
    by_cases hj : j ∈ Set.range ξ
    · obtain ⟨i, rfl⟩ := hj
      rw [Finsupp.mapDomain_apply_of_injective hξ]
      exact hu i
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hj]
      exact dvd_zero p
  · have h' : ∀ u, Finsupp.mapDomain ξ u = β → MvPolynomial.coeff u g = 0 := by
      intro u hu
      by_contra hc
      exact h ⟨u, MvPolynomial.mem_support_iff.2 hc, hu⟩
    rw [MvPolynomial.coeff_rename_eq_zero ξ g β h']
    refine ⟨fun h0 => absurd rfl h0, fun α => ?_⟩
    rw [map_zero]
    exact ⟨F.zero_mem, fun h0 => absurd rfl h0⟩

theorem jacobianSeriesNormal_exists (n m : ℕ)
    (r : Ideal (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))) [r.IsPrime] :
    ∃ (n' e : ℕ) (T : Fin n' → MvPowerSeries (Fin n) κ)
      (hT : ∀ i, MvPowerSeries.constantCoeff (T i) = 0) (ξ : Fin e → Fin m) (k : ℕ)
      (y : Fin k → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)),
      Function.Injective ξ ∧
      Function.Injective ((Ideal.Quotient.mk r).comp (jacobianSeriesNormal_map T hT ξ)) ∧
      (∀ f, Ideal.Quotient.mk r f ∈ Subring.closure
        (Set.range ((Ideal.Quotient.mk r).comp (jacobianSeriesNormal_map T hT ξ)) ∪
          Set.range (fun l => Ideal.Quotient.mk r (y l)))) ∧
      (∀ l, ∃ P : Polynomial (MvPolynomial (Fin e) (MvPowerSeries (Fin n') κ)), P ≠ 0 ∧
        Polynomial.eval₂ ((Ideal.Quotient.mk r).comp (jacobianSeriesNormal_map T hT ξ))
          (Ideal.Quotient.mk r (y l)) P = 0) ∧
      r.height + n' + e ≤ n + m := by
  classical
  set r₀ : Ideal (MvPowerSeries (Fin n) κ) := r.comap MvPolynomial.C with hr₀def
  have : r₀.IsPrime := Ideal.comap_isPrime _ _
  have hr₀ : r₀ ≠ ⊤ := Ideal.IsPrime.ne_top ‹_›
  have : IsLocalRing (MvPowerSeries (Fin n) κ ⧸ r₀) := sepFinite_quotient_isLocalRing r₀ hr₀
  have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) κ ⧸ r₀))
      (MvPowerSeries (Fin n) κ ⧸ r₀) := sepFinite_quotient_isAdicComplete r₀ hr₀

  obtain ⟨s, hmin, hcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing
    (maximalIdeal (MvPowerSeries (Fin n) κ ⧸ r₀))
  set t' : Fin s.card → MvPowerSeries (Fin n) κ ⧸ r₀ := fun i => (s.equivFin.symm i : _) with ht'def
  have hrange : Set.range t' = (s : Set (MvPowerSeries (Fin n) κ ⧸ r₀)) := by
    ext x
    refine ⟨?_, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp [t']⟩⟩
    rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).2
  have hspan_le : Ideal.span (s : Set (MvPowerSeries (Fin n) κ ⧸ r₀)) ≤
      maximalIdeal (MvPowerSeries (Fin n) κ ⧸ r₀) := hmin.1.2
  have ht' : ∀ i, t' i ∈ maximalIdeal (MvPowerSeries (Fin n) κ ⧸ r₀) := fun i =>
    hspan_le (Ideal.subset_span (s.equivFin.symm i).2)
  have hrad : (Ideal.span (Set.range t')).radical =
      maximalIdeal (MvPowerSeries (Fin n) κ ⧸ r₀) := by
    rw [hrange]
    refine le_antisymm ((maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr hspan_le) ?_
    rw [← Ideal.sInf_minimalPrimes]
    exact le_sInf fun q hq => hmin.2 hq.1 (le_maximalIdeal hq.1.1.ne_top)
  have hn : ringKrullDim (MvPowerSeries (Fin n) κ ⧸ r₀) = (s.card : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl

  choose T hTmk using fun i => Ideal.Quotient.mk_surjective (I := r₀) (t' i)
  have hT : ∀ i, MvPowerSeries.constantCoeff (T i) = 0 := by
    intro i
    by_contra h3
    have hu : IsUnit (T i) := MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h3)
    have h2 := ht' i
    rw [← hTmk i, mem_maximalIdeal, mem_nonunits_iff] at h2
    exact h2 (hu.map _)

  set Φ : MvPowerSeries (Fin s.card) κ →+* MvPowerSeries (Fin n) κ :=
    (MvPowerSeries.substAlgHom (R := κ) (MvPowerSeries.hasSubst_of_constantCoeff_zero hT)).toRingHom
    with hΦdef
  have hΦC : ∀ c : κ, Φ (MvPowerSeries.C c) = MvPowerSeries.C c := fun c =>
    (MvPowerSeries.substAlgHom (R := κ) (MvPowerSeries.hasSubst_of_constantCoeff_zero hT)).commutes c
  have hΦX : ∀ i, Φ (MvPowerSeries.X i) = T i := fun i =>
    MvPowerSeries.substAlgHom_X _ i
  have hmaxD : maximalIdeal (MvPowerSeries (Fin n) κ ⧸ r₀) =
      (maximalIdeal (MvPowerSeries (Fin n) κ)).map (Ideal.Quotient.mk r₀) :=
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm

  set ρ : κ →+* ResidueField (MvPowerSeries (Fin n) κ ⧸ r₀) :=
    (residue _).comp ((Ideal.Quotient.mk r₀).comp MvPowerSeries.C) with hρdef
  have hρ : Function.Bijective ρ := by
    refine ⟨ρ.injective, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨MvPowerSeries.constantCoeff b, ?_⟩
    rw [hρdef, RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, ← map_sub,
      residue_eq_zero_iff, hmaxD]
    refine Ideal.mem_map_of_mem _ ?_
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, map_sub,
      MvPowerSeries.constantCoeff_C, sub_self]
    exact not_isUnit_zero
  set ε := RingEquiv.ofBijective ρ hρ with hεdef
  set ι : ResidueField (MvPowerSeries (Fin n) κ ⧸ r₀) →+* MvPowerSeries (Fin n) κ ⧸ r₀ :=
    ((Ideal.Quotient.mk r₀).comp MvPowerSeries.C).comp ε.symm.toRingHom with hιdef
  have hι : ∀ c, residue _ (ι c) = c := fun c => by
    have h1 : residue _ (ι c) = ρ (ε.symm c) := rfl
    rw [h1]
    exact ε.apply_symm_apply c
  set Φ' : MvPowerSeries (Fin s.card) (ResidueField (MvPowerSeries (Fin n) κ ⧸ r₀)) →+*
      MvPowerSeries (Fin n) κ ⧸ r₀ :=
    ((Ideal.Quotient.mk r₀).comp Φ).comp (MvPowerSeries.map ε.symm.toRingHom) with hΦ'def
  have hΦ'C : Φ'.comp MvPowerSeries.C = ι := by
    ext c
    simp only [hΦ'def, hιdef, RingHom.comp_apply, MvPowerSeries.map_C, hΦC]
  have hΦ'X : ∀ i, Φ' (MvPowerSeries.X i) = t' i := fun i => by
    simp only [hΦ'def, RingHom.comp_apply, MvPowerSeries.map_X, hΦX, hTmk]
  obtain ⟨hfin', hinj'⟩ := cohen_finite_injective ι hι hn t' ht' hrad Φ' hΦ'C hΦ'X
  set ΦD : MvPowerSeries (Fin s.card) κ →+* MvPowerSeries (Fin n) κ ⧸ r₀ :=
    (Ideal.Quotient.mk r₀).comp Φ with hΦDdef
  have hleft : ∀ f : MvPowerSeries (Fin s.card) κ,
      MvPowerSeries.map ε.symm.toRingHom (MvPowerSeries.map ε.toRingHom f) = f := fun f => by
    ext d
    simp
  have hΦD : ΦD = Φ'.comp (MvPowerSeries.map ε.toRingHom) := by
    ext f : 1
    simp only [hΦDdef, hΦ'def, RingHom.comp_apply, hleft]
  have hsurjε : Function.Surjective (MvPowerSeries.map (σ := Fin s.card) ε.toRingHom) := fun f =>
    ⟨MvPowerSeries.map ε.symm.toRingHom f, by ext d; simp⟩
  have hinjε : Function.Injective (MvPowerSeries.map (σ := Fin s.card) ε.toRingHom) :=
    fun f g h => by rw [← hleft f, h, hleft]
  have hfinD : ΦD.Finite := hΦD ▸ hfin'.comp (RingHom.Finite.of_surjective _ hsurjε)
  have hinjD : Function.Injective ΦD := hΦD ▸ hinj'.comp hinjε

  let _ : Algebra (MvPowerSeries (Fin s.card) κ) (MvPowerSeries (Fin n) κ ⧸ r₀) := ΦD.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin s.card) κ) (MvPowerSeries (Fin n) κ ⧸ r₀) := hfinD
  have hintD : Algebra.IsIntegral (MvPowerSeries (Fin s.card) κ) (MvPowerSeries (Fin n) κ ⧸ r₀) :=
    inferInstance
  obtain ⟨s', v, hv⟩ := Module.Finite.exists_fin (R := MvPowerSeries (Fin s.card) κ)
    (M := MvPowerSeries (Fin n) κ ⧸ r₀)
  choose ã hã using fun l => Ideal.Quotient.mk_surjective (I := r₀) (v l)

  have : r.LiesOver r₀ := ⟨rfl⟩
  set δ : (MvPowerSeries (Fin n) κ ⧸ r₀) →+* (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) :=
    algebraMap _ _ with hδdef
  have hδmk : ∀ a, δ (Ideal.Quotient.mk r₀ a) = Ideal.Quotient.mk r (MvPolynomial.C a) :=
    fun a => rfl
  have hδinj : Function.Injective δ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hδmk, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  let _ : Algebra (MvPowerSeries (Fin s.card) κ)
      (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) := (δ.comp ΦD).toAlgebra
  have : IsScalarTower (MvPowerSeries (Fin s.card) κ) (MvPowerSeries (Fin n) κ ⧸ r₀)
      (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hφ0 : ∀ c, algebraMap (MvPowerSeries (Fin s.card) κ)
      (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) c =
        Ideal.Quotient.mk r (MvPolynomial.C (Φ c)) := fun c => rfl

  have hgen : ∀ f : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ),
      Ideal.Quotient.mk r f ∈ Subring.closure
        (Set.range (algebraMap (MvPowerSeries (Fin s.card) κ)
          (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r)) ∪
          (Set.range (fun l => δ (v l)) ∪
            Set.range (fun j => Ideal.Quotient.mk r (MvPolynomial.X j)))) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have ha : Ideal.Quotient.mk r₀ a ∈
          Submodule.span (MvPowerSeries (Fin s.card) κ) (Set.range v) := by
        rw [hv]
        exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.1 ha
      rw [← hδmk, ← hc, map_sum]
      refine Subring.sum_mem _ fun l _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨c l, rfl⟩))
        (Subring.subset_closure (Or.inr (Or.inl ⟨l, rfl⟩)))
    | add f g hf hg =>
      rw [map_add]
      exact Subring.add_mem _ hf hg
    | mul_X f j hf =>
      rw [map_mul]
      exact Subring.mul_mem _ hf (Subring.subset_closure (Or.inr (Or.inr ⟨j, rfl⟩)))

  set s0 : Set (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) :=
    Set.range (fun l => δ (v l)) ∪ Set.range (fun j => Ideal.Quotient.mk r (MvPolynomial.X j))
    with hs0def
  have hadj : Algebra.adjoin (MvPowerSeries (Fin s.card) κ) s0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine (Subring.closure_le.2 ?_ :
      Subring.closure _ ≤ (Algebra.adjoin (MvPowerSeries (Fin s.card) κ) s0).toSubring) (hgen f)
    rintro _ (⟨c, rfl⟩ | hs)
    · exact (Algebra.adjoin (MvPowerSeries (Fin s.card) κ) s0).algebraMap_mem c
    · exact Algebra.subset_adjoin hs
  have : Algebra.IsAlgebraic (Algebra.adjoin (MvPowerSeries (Fin s.card) κ) s0)
      (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) := ⟨fun x => by
    have hx : x ∈ Algebra.adjoin (MvPowerSeries (Fin s.card) κ) s0 := by
      rw [hadj]
      exact Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : Algebra.adjoin (MvPowerSeries (Fin s.card) κ) s0)⟩
  have : FaithfulSMul (MvPowerSeries (Fin s.card) κ)
      (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (hδinj.comp hinjD)
  obtain ⟨t, hts, htb⟩ := exists_isTranscendenceBasis_subset (R := MvPowerSeries (Fin s.card) κ) s0
  have htX : t ⊆ Set.range (fun j => Ideal.Quotient.mk r (MvPolynomial.X j)) := by
    intro x hx
    rcases hts hx with ⟨l, rfl⟩ | h
    · exfalso
      apply htb.1.transcendental ⟨_, hx⟩
      exact ((Algebra.IsIntegral.isIntegral (R := MvPowerSeries (Fin s.card) κ) (v l)).map
        (IsScalarTower.toAlgHom (MvPowerSeries (Fin s.card) κ) (MvPowerSeries (Fin n) κ ⧸ r₀)
          (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r))).isAlgebraic
    · exact h
  have : Finite t := ((Set.finite_range _).subset htX).to_subtype
  set eqv := Finite.equivFin t with heqv
  set τ : Fin (Nat.card t) → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r :=
    fun i => (eqv.symm i : _) with hτdef
  have hτX : ∀ i, ∃ j, Ideal.Quotient.mk r (MvPolynomial.X j) = τ i := fun i => htX (eqv.symm i).2
  choose ξ hξ using hτX
  have hτinj : Function.Injective τ := Subtype.val_injective.comp eqv.symm.injective
  have hξinj : Function.Injective ξ := fun i i' h => hτinj (by rw [← hξ, ← hξ, h])
  have hind : AlgebraicIndependent (MvPowerSeries (Fin s.card) κ) τ :=
    htb.1.comp eqv.symm eqv.symm.injective
  have hψ : (Ideal.Quotient.mk r).comp (jacobianSeriesNormal_map T hT ξ) =
      (MvPolynomial.aeval τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [jacobianSeriesNormal_map, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.map_C, MvPolynomial.rename_C, MvPolynomial.aeval_C]
      rfl
    · intro i
      simp only [jacobianSeriesNormal_map, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.aeval_X, hξ]
  refine ⟨s.card, Nat.card t, T, hT, ξ, s' + m,
    Fin.append (fun l => MvPolynomial.C (ã l)) (fun j => MvPolynomial.X j), hξinj, ?_, ?_, ?_, ?_⟩
  · rw [hψ]
    exact algebraicIndependent_iff_injective_aeval.1 hind
  · intro f
    refine Subring.closure_mono ?_ (hgen f)
    rintro _ (⟨c, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩)
    · refine Or.inl ⟨MvPolynomial.C c, ?_⟩
      rw [hψ]
      exact MvPolynomial.aeval_C _ _
    · refine Or.inr ⟨Fin.castAdd m l, ?_⟩
      simp [← hã l, hδmk]
    · refine Or.inr ⟨Fin.natAdd s' j, ?_⟩
      simp
  · have hψC : ((Ideal.Quotient.mk r).comp (jacobianSeriesNormal_map T hT ξ)).comp MvPolynomial.C =
        algebraMap (MvPowerSeries (Fin s.card) κ)
          (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) := by
      ext c
      rw [RingHom.comp_apply, hψ]
      exact MvPolynomial.aeval_C _ _
    intro l
    induction l using Fin.addCases with
    | left l =>
      obtain ⟨P, hPm, hP⟩ := (Algebra.IsIntegral.isIntegral (R := MvPowerSeries (Fin s.card) κ)
        (v l)).map (IsScalarTower.toAlgHom (MvPowerSeries (Fin s.card) κ)
          (MvPowerSeries (Fin n) κ ⧸ r₀) (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r))
      refine ⟨P.map MvPolynomial.C, (hPm.map _).ne_zero, ?_⟩
      rw [Fin.append_left, Polynomial.eval₂_map, hψC]
      have hx : Ideal.Quotient.mk r (MvPolynomial.C (ã l)) =
          IsScalarTower.toAlgHom (MvPowerSeries (Fin s.card) κ) (MvPowerSeries (Fin n) κ ⧸ r₀)
            (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) (v l) := by
        rw [IsScalarTower.coe_toAlgHom', ← hã l]
        rfl
      rw [hx]
      exact hP
    | right j =>
      have halg := htb.isAlgebraic
      obtain ⟨Q, hQ0, hQ⟩ := halg.isAlgebraic (Ideal.Quotient.mk r (MvPolynomial.X j))
      have hr : Set.range (Subtype.val : t → MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) =
          Set.range τ := by
        ext x
        refine ⟨fun ⟨a, ha⟩ => ⟨eqv a, by rw [hτdef]; simp only [Equiv.symm_apply_apply]; exact ha⟩,
          fun ⟨i, hi⟩ => ⟨eqv.symm i, hi⟩⟩
      set κ' := (hind.aevalEquiv.symm.toRingEquiv.toRingHom).comp
        (Subalgebra.equivOfEq _ _ (congrArg (Algebra.adjoin (MvPowerSeries (Fin s.card) κ)) hr)).toRingEquiv.toRingHom
        with hκ'def
      have hκinj : Function.Injective κ' := by
        rw [hκ'def]
        exact hind.aevalEquiv.symm.injective.comp
          (Subalgebra.equivOfEq _ _ (congrArg (Algebra.adjoin (MvPowerSeries (Fin s.card) κ)) hr)).injective
      refine ⟨Q.map κ', (Polynomial.map_ne_zero_iff hκinj).2 hQ0, ?_⟩
      rw [Fin.append_right, Polynomial.eval₂_map]
      have hcomp : ((Ideal.Quotient.mk r).comp (jacobianSeriesNormal_map T hT ξ)).comp κ' =
          algebraMap _ (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) := by
        have h1 : ∀ z, (MvPolynomial.aeval τ) (hind.aevalEquiv.symm z) =
            (z : MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) := fun z => by
          rw [← AlgebraicIndependent.aevalEquiv_apply_coe hind, AlgEquiv.apply_symm_apply]
        ext q
        rw [RingHom.comp_apply, hψ, hκ'def]
        exact h1 _
      rw [hcomp]
      exact hQ
  · have : FaithfulSMul (MvPowerSeries (Fin n) κ) (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (MvPolynomial.C_injective _ _)
    have hineq := dimensionInequality (A := MvPowerSeries (Fin n) κ)
      (B := MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ)) r₀ r
    have htrB : (Algebra.trdeg (MvPowerSeries (Fin n) κ)
        (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ))).toENat = m := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    have : FaithfulSMul (MvPowerSeries (Fin s.card) κ) (MvPowerSeries (Fin n) κ ⧸ r₀) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hinjD
    have : FaithfulSMul (MvPowerSeries (Fin n) κ ⧸ r₀)
        (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hδinj
    have hadd := trdeg_add_eq (MvPowerSeries (Fin s.card) κ)
      (MvPowerSeries (Fin n) κ ⧸ r₀) (A := MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r)
    rw [trdeg_eq_zero, zero_add, ← htb.cardinalMk_eq_trdeg] at hadd
    have htrq : (Algebra.trdeg (MvPowerSeries (Fin n) κ ⧸ r₀)
        (MvPolynomial (Fin m) (MvPowerSeries (Fin n) κ) ⧸ r)).toENat = Nat.card t := by
      rw [hadd]
      simp
    have hr₀n : r₀.height + s.card = n := by
      have h1 := mvPowerSeries_height_add_ringKrullDim_quotient (k := κ) (Fin n) r₀
      rw [hn, Fintype.card_fin] at h1
      exact_mod_cast h1
    rw [htrq, htrB] at hineq
    calc r.height + s.card + Nat.card t = (r.height + Nat.card t) + s.card := by ring
      _ ≤ (r₀.height + m) + s.card := add_le_add hineq le_rfl
      _ = (r₀.height + s.card) + m := by ring
      _ = n + m := by rw [hr₀n]

end Excellent

end LargeCharacteristic

end
