import Mathlib
import LargeCharacteristic.Mixed.CohenRing
import LargeCharacteristic.Foundations.CompleteLocal
import LargeCharacteristic.Foundations.Dimension

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

open IsLocalRing

private theorem cohenStructure_subst {R S : Type*} [CommRing R] [CommRing S] (j : R →+* S)
    (I : Ideal S) [IsAdicComplete I S] {n : ℕ} (y : Fin n → S) (hy : ∀ i, y i ∈ I) :
    ∃ Φ : MvPowerSeries (Fin n) R →+* S,
      Φ.comp MvPowerSeries.C = j ∧ ∀ i, Φ (MvPowerSeries.X i) = y i := by
  classical
  let ev : MvPolynomial (Fin n) R →+* S := MvPolynomial.eval₂Hom j y
  have hmap : ∀ N, MvPolynomial.idealOfVars (Fin n) R ^ N ≤ (I ^ N).comap ev := by
    intro N
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ N
    rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa [ev] using hy i
  let g : ∀ N : ℕ, MvPowerSeries (Fin n) R →+* S ⧸ I ^ N := fun N =>
    (Ideal.quotientMap (I ^ N) ev (hmap N)).comp
      (MvPowerSeries.truncTotalAlgHom (Fin n) R N).toRingHom
  have hg : ∀ N F, g N F = Ideal.Quotient.mk (I ^ N) (ev (MvPowerSeries.truncTotal N F)) :=
    fun N F => rfl
  have hf : ∀ {a b : ℕ} (hab : a ≤ b), (Ideal.Quotient.factorPow I hab).comp (g b) = g a := by
    intro a b hab
    ext F
    rw [RingHom.comp_apply, hg, hg, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
    exact hmap a (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hab le_rfl F)
  let Φ : MvPowerSeries (Fin n) R →+* S := IsAdicComplete.liftRingHom I g hf
  have hΦ : ∀ N F, Ideal.Quotient.mk (I ^ N) (Φ F) = g N F := fun N F =>
    IsAdicComplete.mk_liftRingHom I g hf N F
  have hpoly : ∀ Q : MvPolynomial (Fin n) R, Φ (Q : MvPowerSeries (Fin n) R) = ev Q := by
    intro Q
    rw [IsHausdorff.eq_iff_smodEq (I := I)]
    intro N
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, hΦ, hg,
      Ideal.Quotient.eq, ← map_sub]
    apply hmap N
    rw [MvPolynomial.mem_pow_idealOfVars_iff']
    intro x hx
    rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal _ hx, MvPolynomial.coeff_coe,
      sub_self]
  refine ⟨Φ, RingHom.ext fun c => ?_, fun i => ?_⟩
  · rw [RingHom.comp_apply, ← MvPolynomial.coe_C, hpoly]
    exact MvPolynomial.eval₂Hom_C j y c
  · rw [← MvPolynomial.coe_X, hpoly]
    exact MvPolynomial.eval₂Hom_X' j y i

private theorem cohenStructure_mem_span_X {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPowerSeries (Fin n) R} (hf : MvPowerSeries.constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) R)) := by
  classical
  let sel : (Fin n →₀ ℕ) → Option (Fin n) := fun ν =>
    if h : ν.support.Nonempty then some (ν.support.min' h) else none
  have hsel : ∀ ν j, sel ν = some j → ν j ≠ 0 := by
    intro ν j h
    simp only [sel] at h
    split_ifs at h with h'
    cases h
    exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ h')
  have hsel' : ∀ ν : Fin n →₀ ℕ, ν ≠ 0 → ∃ j, sel ν = some j := by
    intro ν hν
    have h' : ν.support.Nonempty := Finsupp.support_nonempty_iff.mpr hν
    exact ⟨ν.support.min' h', by simp [sel, hν]⟩
  let g : Fin n → MvPowerSeries (Fin n) R := fun j μ =>
    if sel (μ + Finsupp.single j 1) = some j then
      MvPowerSeries.coeff (μ + Finsupp.single j 1) f else 0
  have hg : ∀ j μ, MvPowerSeries.coeff μ (g j) =
      if sel (μ + Finsupp.single j 1) = some j then
        MvPowerSeries.coeff (μ + Finsupp.single j 1) f else 0 := fun j μ => rfl
  have hX : ∀ j, (MvPowerSeries.X j : MvPowerSeries (Fin n) R) =
      MvPowerSeries.monomial (Finsupp.single j 1) 1 := fun j => rfl
  have hfg : f = ∑ j, MvPowerSeries.X j * g j := by
    ext ν
    rw [map_sum]
    simp_rw [hX, MvPowerSeries.coeff_monomial_mul, one_mul]
    by_cases hν : ν = 0
    · subst hν
      simp [hf]
    · obtain ⟨j₀, hj₀⟩ := hsel' ν hν
      rw [Finset.sum_eq_single j₀]
      · have hle : Finsupp.single j₀ 1 ≤ ν :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (hsel ν j₀ hj₀))
        rw [if_pos hle, hg, tsub_add_cancel_of_le hle, if_pos hj₀]
      · intro j _ hj
        split_ifs with hle
        · rw [hg, tsub_add_cancel_of_le hle, if_neg]
          rw [hj₀]
          exact fun h => hj (Option.some_injective _ h).symm
        · rfl
      · intro h
        exact absurd (Finset.mem_univ j₀) h
  rw [hfg]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

private theorem cohenStructure_iInf_smul_eq_bot {R D : Type*} [CommRing R] [CommRing D]
    [IsNoetherianRing D] [IsLocalRing D] {n : ℕ} [Algebra (MvPowerSeries (Fin n) R) D]
    (ht : ∀ i, algebraMap (MvPowerSeries (Fin n) R) D (MvPowerSeries.X i) ∈ maximalIdeal D) :
    ⨅ N : ℕ, Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) R)) ^ N •
      (⊤ : Submodule (MvPowerSeries (Fin n) R) D) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hle : (Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) R))).map
      (algebraMap (MvPowerSeries (Fin n) R) D) ≤ maximalIdeal D := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ht i
  have hm : ∀ N : ℕ, x ∈ maximalIdeal D ^ N := fun N => by
    have h := (Submodule.mem_iInf _).1 hx N
    rw [Ideal.smul_top_eq_map, Ideal.map_pow] at h
    exact Ideal.pow_right_mono hle N h
  have hk := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal D)
    (maximalIdeal.isMaximal D).ne_top
  have hx' : x ∈ ⨅ N : ℕ, maximalIdeal D ^ N := (Submodule.mem_iInf _).2 hm
  rw [hk] at hx'
  exact hx'

private theorem cohenStructure_lift_mod {Co D : Type*} [CommRing Co] [CommRing D]
    [IsNoetherianRing D] [IsLocalRing D] {p : ℕ} (hC : IsCohenRing p Co) (φ : Co →+* D)
    (J : Ideal D) (hJ : J ≤ maximalIdeal D) (hp : (p : D) ∈ maximalIdeal D) {s : ℕ}
    (e : Fin s → D)
    (h0 : ∀ x : D, ∃ c : Fin s → Co, x - ∑ i, φ (c i) * e i ∈ J ⊔ Ideal.span {(p : D)}) :
    ∀ x : D, ∃ c : Fin s → Co, x - ∑ i, φ (c i) * e i ∈ J := by
  classical
  have := hC.isAdicComplete
  let _ : Algebra Co (D ⧸ J) := ((Ideal.Quotient.mk J).comp φ).toAlgebra
  have halg : ∀ c, algebraMap Co (D ⧸ J) c = Ideal.Quotient.mk J (φ c) := fun _ => rfl
  let e' : Fin s → D ⧸ J := fun i => Ideal.Quotient.mk J (e i)
  have hI : (Ideal.span {(p : Co)}).FG := Submodule.fg_span_singleton _
  have hJt : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hJ
  have : Nontrivial (D ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJt
  have : IsLocalRing (D ⧸ J) :=
    .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hpq : (p : D ⧸ J) ∈ maximalIdeal (D ⧸ J) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
      ← map_natCast (Ideal.Quotient.mk J)]
    exact Ideal.mem_map_of_mem _ hp
  have hE : ⨅ N : ℕ, Ideal.span {(p : Co)} ^ N • (⊤ : Submodule Co (D ⧸ J)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hk := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {(p : D ⧸ J)})
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal (D ⧸ J)).ne_top
        ((Ideal.span_singleton_le_iff_mem _).2 hpq))
    have hm : ∀ N : ℕ, x ∈ Ideal.span {(p : D ⧸ J)} ^ N := fun N => by
      have h := (Submodule.mem_iInf _).1 hx N
      rw [Ideal.smul_top_eq_map, Ideal.map_pow, Ideal.map_span, Set.image_singleton,
        map_natCast] at h
      exact h
    have hx' : x ∈ ⨅ N : ℕ, Ideal.span {(p : D ⧸ J)} ^ N := (Submodule.mem_iInf _).2 hm
    rw [hk] at hx'
    exact hx'
  have hsum : ∀ c : Fin s → Co,
      ∑ i, c i • e' i = Ideal.Quotient.mk J (∑ i, φ (c i) * e i) := by
    intro c
    simp only [Algebra.smul_def, halg, e', map_sum, map_mul]
  have he : Submodule.span Co (Set.range e') ⊔ Ideal.span {(p : Co)} • (⊤ : Submodule Co (D ⧸ J))
      = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := h0 x
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hc
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    have hx : Ideal.Quotient.mk J x = ∑ i, c i • e' i + (p : Co) • Ideal.Quotient.mk J d := by
      rw [hsum, Algebra.smul_def, halg, map_natCast, ← map_mul, ← map_add, Ideal.Quotient.eq]
      have ha' : a = x - ∑ i, φ (c i) * e i - d * (p : D) := by rw [← hab]; ring
      rw [show x - (∑ i, φ (c i) * e i + (p : D) * d) = a by rw [ha']; ring]
      exact ha
    rw [hx]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) ?_
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  have hspan := completeNakayama_span_eq_top _ hI hE e' he
  intro x
  have hx : Ideal.Quotient.mk J x ∈ Submodule.span Co (Set.range e') := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Co).1 hx
  refine ⟨c, ?_⟩
  rw [hsum, Ideal.Quotient.eq] at hc
  rw [← neg_mem_iff, neg_sub]
  exact hc

private theorem cohenStructure_exists_gen {Co D : Type*} [CommRing Co] [CommRing D]
    [IsNoetherianRing D] [IsLocalRing D] (φ : Co →+* D)
    (hφ : ∀ d, ∃ c, residue D (φ c) = residue D d) (N : ℕ) :
    ∃ (s : ℕ) (e : Fin s → D), ∀ x : D, ∃ c : Fin s → Co,
      x - ∑ i, φ (c i) * e i ∈ maximalIdeal D ^ N := by
  induction N with
  | zero => exact ⟨0, Fin.elim0, fun x => ⟨Fin.elim0, by simp⟩⟩
  | succ N ih =>
    obtain ⟨s, e, he⟩ := ih
    obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (IsNoetherian.noetherian (maximalIdeal D ^ N))
    refine ⟨s + r, Fin.append e g, fun x => ?_⟩
    obtain ⟨c, hc⟩ := he x
    rw [← hg] at hc
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun D).1 hc
    choose c' hc' using fun j => hφ (a j)
    refine ⟨Fin.append c c', ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have hrw : x - (∑ i, φ (c i) * e i + ∑ j, φ (c' j) * g j) =
        ∑ j, (a j - φ (c' j)) * g j := by
      rw [← sub_sub, ← ha]
      simp only [smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    rw [hrw, pow_succ']
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ ?_
    · rw [← residue_eq_zero_iff, map_sub, hc' j, sub_self]
    · rw [← hg]
      exact Submodule.subset_span ⟨j, rfl⟩

private theorem cohenStructure_span_eq {Co D : Type*} [CommRing Co] [CommRing D]
    [IsNoetherianRing D] [IsLocalRing D] [IsAdicComplete (maximalIdeal D) D] {n : ℕ}
    (φ : Co →+* D) (Φ : MvPowerSeries (Fin n) Co →+* D) (hΦC : Φ.comp MvPowerSeries.C = φ)
    (t : Fin n → D) (ht : ∀ i, t i ∈ maximalIdeal D) (hΦX : ∀ i, Φ (MvPowerSeries.X i) = t i)
    {s : ℕ} (e : Fin s → D)
    (h0 : ∀ x : D, ∃ c : Fin s → Co, x - ∑ i, φ (c i) * e i ∈ Ideal.span (Set.range t)) :
    ∀ x : D, ∃ F : Fin s → MvPowerSeries (Fin n) Co, x = ∑ i, Φ (F i) * e i := by
  classical
  let _ : Algebra (MvPowerSeries (Fin n) Co) D := Φ.toAlgebra
  have halg : ∀ a, algebraMap (MvPowerSeries (Fin n) Co) D a = Φ a := fun _ => rfl
  have hE := cohenStructure_iInf_smul_eq_bot (R := Co) (D := D) (n := n)
    (fun i => by rw [halg, hΦX]; exact ht i)
  have hI : (Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) Co))).FG :=
    Submodule.fg_span (Set.finite_range _)
  have hXt : Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) Co)) •
      (⊤ : Submodule (MvPowerSeries (Fin n) Co) D) =
      (Ideal.span (Set.range t)).restrictScalars (MvPowerSeries (Fin n) Co) := by
    rw [Ideal.smul_top_eq_map, Ideal.map_span, ← Set.range_comp]
    congr 3
    funext i
    simp [halg, hΦX]
  have he : Submodule.span (MvPowerSeries (Fin n) Co) (Set.range e) ⊔
      Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) Co)) •
        (⊤ : Submodule (MvPowerSeries (Fin n) Co) D) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    rw [hXt]
    obtain ⟨c, hc⟩ := h0 x
    have hx : x = ∑ i, (MvPowerSeries.C (c i) : MvPowerSeries (Fin n) Co) • e i +
        (x - ∑ i, φ (c i) * e i) := by
      simp only [Algebra.smul_def, halg, ← hΦC, RingHom.comp_apply]
      ring
    rw [hx]
    refine Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) ?_
    exact hc
  have hspan := completeNakayama_span_eq_top _ hI hE e he
  intro x
  have hx : x ∈ Submodule.span (MvPowerSeries (Fin n) Co) (Set.range e) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨F, hF⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  refine ⟨F, ?_⟩
  rw [← hF]
  simp only [Algebra.smul_def, halg]

private theorem cohenStructure_ringKrullDim_le {p : ℕ} {Co : Type*} [CommRing Co] [IsLocalRing Co]
    [IsNoetherianRing Co] (hC : IsCohenRing p Co) (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) Co) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  let T : Set (MvPowerSeries (Fin n) Co) :=
    insert (MvPowerSeries.C (p : Co)) (Set.range MvPowerSeries.X)
  have hm : maximalIdeal (MvPowerSeries (Fin n) Co) = Ideal.span T := by
    apply le_antisymm
    · intro F hF
      have h0 : MvPowerSeries.constantCoeff F ∈ Ideal.span {(p : Co)} := by
        rw [← hC.mem_nonunits_iff, mem_nonunits_iff]
        exact fun hu => (mem_maximalIdeal _).1 hF ((MvPowerSeries.isUnit_iff_constantCoeff).2 hu)
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h0
      have hsplit : F = MvPowerSeries.C a * MvPowerSeries.C (p : Co) +
          (F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) := by
        rw [← map_mul, ha]
        ring
      rw [hsplit]
      refine add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))) ?_
      have h1 := cohenStructure_mem_span_X
        (f := F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) (by simp)
      exact Ideal.span_mono (Set.subset_insert _ _) h1
    · rw [Ideal.span_le]
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff,
          MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C]
        exact mem_nonunits_iff.1 ((hC.mem_nonunits_iff _).2 (Ideal.mem_span_singleton_self _))
      · rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff,
          MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
        exact not_isUnit_zero
  refine (ringKrullDim_le_spanFinrank_maximalIdeal _).trans ?_
  rw [hm]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := MvPowerSeries (Fin n) Co)
    (s := T) ((Set.finite_range _).insert _)
  have h2 : T.ncard ≤ n + 1 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    have : (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) Co)).ncard ≤ n := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      simp
    omega
  exact_mod_cast h1.trans h2

variable (p : ℕ) [Fact p.Prime] (D : Type u) [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
  [IsAdicComplete (maximalIdeal D) D] [CharP (ResidueField D) p]

private theorem cohenStructure_exists_lift :
    ∃ (Co : Type u) (_ : CommRing Co) (φ : Co →+* D), IsCohenRing p Co ∧
      ∀ d, ∃ c, residue D (φ c) = residue D d := by
  obtain ⟨Co, _, ρ, hC, hρ, -, hlift⟩ := cohenRing_exists p (ResidueField D)
  obtain ⟨φ, hφ⟩ := hlift D (RingHom.id _)
  refine ⟨Co, inferInstance, φ, hC, fun d => ?_⟩
  obtain ⟨c, hc⟩ := hρ (residue D d)
  exact ⟨c, by rw [hφ, RingHom.id_apply, hc]⟩

private theorem cohenStructure_natCast_mem : (p : D) ∈ maximalIdeal D := by
  rw [← residue_eq_zero_iff, map_natCast]
  exact CharP.cast_eq_zero _ p

theorem cohenStructure_exists_surjective_of_span {n : ℕ} (t : Fin n → D)
    (ht : Ideal.span (insert (p : D) (Set.range t)) = maximalIdeal D) :
    ∃ (C : Type u) (_ : CommRing C) (ψ : MvPowerSeries (Fin n) C →+* D),
      IsCohenRing p C ∧ Function.Surjective ψ ∧ ∀ i, ψ (MvPowerSeries.X i) = t i := by
  obtain ⟨Co, _, φ, hC, hφ⟩ := cohenStructure_exists_lift p D
  have hspan : Ideal.span (Set.range t) ⊔ Ideal.span {(p : D)} = maximalIdeal D := by
    rw [sup_comm, ← Ideal.span_insert, ht]
  have htm : ∀ i, t i ∈ maximalIdeal D := fun i => by
    rw [← hspan]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hJ : Ideal.span (Set.range t) ≤ maximalIdeal D := hspan ▸ le_sup_left
  obtain ⟨Φ, hΦC, hΦX⟩ := cohenStructure_subst φ (maximalIdeal D) t htm
  have h2 := cohenStructure_lift_mod hC φ _ hJ (cohenStructure_natCast_mem p D)
    (fun _ : Fin 1 => (1 : D)) fun x => by
      obtain ⟨c, hc⟩ := hφ x
      refine ⟨fun _ => c, ?_⟩
      rw [hspan, Fin.sum_univ_one, mul_one, ← residue_eq_zero_iff, map_sub, hc, sub_self]
  have h3 := cohenStructure_span_eq φ Φ hΦC t htm hΦX _ h2
  refine ⟨Co, inferInstance, Φ, hC, fun x => ?_, hΦX⟩
  obtain ⟨F, hF⟩ := h3 x
  exact ⟨F 0, by rw [hF, Fin.sum_univ_one, mul_one]⟩

theorem cohenStructure_exists_surjective :
    ∃ (C : Type u) (_ : CommRing C) (n : ℕ) (ψ : MvPowerSeries (Fin n) C →+* D),
      IsCohenRing p C ∧ Function.Surjective ψ ∧ ∀ i, ψ (MvPowerSeries.X i) ∈ maximalIdeal D := by
  obtain ⟨n, t, ht⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (maximalIdeal D))
  have hp := cohenStructure_natCast_mem p D
  have ht' : Ideal.span (insert (p : D) (Set.range t)) = maximalIdeal D := by
    rw [Ideal.span_insert]
    change Ideal.span {(p : D)} ⊔ Submodule.span D (Set.range t) = _
    rw [ht]
    exact sup_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 hp)
  obtain ⟨C, _, ψ, hC, hs, hX⟩ := cohenStructure_exists_surjective_of_span p D t ht'
  refine ⟨C, inferInstance, n, ψ, hC, hs, fun i => ?_⟩
  rw [hX, ← ht]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem cohenStructure_exists_finite_of_isDomain [IsDomain D] (hp : (p : D) ≠ 0) :
    ∃ (C : Type u) (_ : CommRing C) (n : ℕ) (ψ : MvPowerSeries (Fin n) C →+* D),
      IsCohenRing p C ∧ Function.Injective ψ ∧ ψ.Finite ∧
        ringKrullDim D = ((n + 1 : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨Co, _, φ, hC, hφ⟩ := cohenStructure_exists_lift p D
  have hpm := cohenStructure_natCast_mem p D
  have : IsDomain Co := hC.isDomain
  have : IsLocalRing Co := hC.isLocalRing
  have : IsDiscreteValuationRing Co := hC.isDiscreteValuationRing
  have hPt : Ideal.span {(p : D)} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 hpm)
  have : Nontrivial (D ⧸ Ideal.span {(p : D)}) := Ideal.Quotient.nontrivial_iff.mpr hPt
  have : IsLocalRing (D ⧸ Ideal.span {(p : D)}) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  obtain ⟨s, hs, hcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing
    (maximalIdeal (D ⧸ Ideal.span {(p : D)}))
  let tb : Fin s.card → D ⧸ Ideal.span {(p : D)} := fun i => (s.equivFin.symm i : _)
  have htb : Set.range tb = (s : Set (D ⧸ Ideal.span {(p : D)})) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hy
      exact ⟨s.equivFin ⟨y, hy⟩, by simp [tb]⟩
  choose t ht using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {(p : D)}) (tb i)
  have hmapJ : (Ideal.span (Set.range t)).map (Ideal.Quotient.mk (Ideal.span {(p : D)})) =
      Ideal.span (s : Set (D ⧸ Ideal.span {(p : D)})) := by
    rw [Ideal.map_span, ← Set.range_comp, ← htb]
    congr 2
    funext i
    exact ht i
  have hsle : Ideal.span (s : Set (D ⧸ Ideal.span {(p : D)})) ≤
      maximalIdeal (D ⧸ Ideal.span {(p : D)}) := hs.1.2
  have htm : ∀ i, t i ∈ maximalIdeal D := by
    intro i
    have h1 : Ideal.Quotient.mk (Ideal.span {(p : D)}) (t i) ∈
        maximalIdeal (D ⧸ Ideal.span {(p : D)}) := by
      rw [ht i]
      exact hsle (Ideal.subset_span (by rw [← htb]; exact ⟨i, rfl⟩))
    exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h1 (hu.map _)
  have hJ : Ideal.span (Set.range t) ≤ maximalIdeal D := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact htm i
  have : IsArtinianRing ((D ⧸ Ideal.span {(p : D)}) ⧸
      Ideal.span (s : Set (D ⧸ Ideal.span {(p : D)}))) :=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ hs
  obtain ⟨N0, hN0⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient
    (Ideal.span (s : Set (D ⧸ Ideal.span {(p : D)})))
  have hmN : maximalIdeal D ^ N0 ≤ Ideal.span (Set.range t) ⊔ Ideal.span {(p : D)} := by
    intro x hx
    have h1 : Ideal.Quotient.mk (Ideal.span {(p : D)}) x ∈
        (Ideal.span (Set.range t)).map (Ideal.Quotient.mk (Ideal.span {(p : D)})) := by
      rw [hmapJ]
      apply hN0
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective,
        ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hx
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h1
    exact h1
  obtain ⟨s', e, he⟩ := cohenStructure_exists_gen φ hφ N0
  have h2 := cohenStructure_lift_mod hC φ _ hJ hpm e fun x => by
    obtain ⟨c, hc⟩ := he x
    exact ⟨c, hmN hc⟩
  obtain ⟨Φ, hΦC, hΦX⟩ := cohenStructure_subst φ (maximalIdeal D) t htm
  have h3 := cohenStructure_span_eq φ Φ hΦC t htm hΦX e h2
  have hfin : Φ.Finite := by
    let _ : Algebra (MvPowerSeries (Fin s.card) Co) D := Φ.toAlgebra
    change Module.Finite (MvPowerSeries (Fin s.card) Co) D
    refine ⟨⟨Finset.univ.image e, eq_top_iff.2 fun x _ => ?_⟩⟩
    obtain ⟨F, hF⟩ := h3 x
    rw [hF, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hsm : Φ (F i) * e i = F i • e i := by
      rw [Algebra.smul_def]
      rfl
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hDp : ringKrullDim (D ⧸ Ideal.span {(p : D)}) = (s.card : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl
  have hdim : ringKrullDim D = ((s.card + 1 : ℕ) : WithBot ℕ∞) := by
    apply le_antisymm
    · have h := ringKrullDim_le_ringKrullDim_quotient_add_card ({(p : D)} : Finset D) (by
        rw [Finset.coe_singleton, Set.singleton_subset_iff,
          IsLocalRing.ringJacobson_eq_maximalIdeal]
        exact hpm)
      rw [Finset.coe_singleton, Finset.card_singleton, hDp] at h
      exact_mod_cast h
    · have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hp)
      rw [hDp] at h
      exact_mod_cast h
  refine ⟨Co, inferInstance, s.card, Φ, hC, ?_, hfin, hdim⟩
  by_contra hni
  have hker : RingHom.ker Φ ≠ ⊥ := fun h => hni ((RingHom.injective_iff_ker_eq_bot Φ).mpr h)
  have : IsDomain (MvPowerSeries (Fin s.card) Co) := NoZeroDivisors.to_isDomain _
  have hS := cohenStructure_ringKrullDim_le hC s.card
  have hlt := ringKrullDim_quotient_lt (RingHom.ker Φ) hker
    (lt_of_le_of_lt hS (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)))
  have hfk : (RingHom.kerLift Φ).Finite := by
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (RingHom.ker Φ))
    have hc : (RingHom.kerLift Φ).comp (Ideal.Quotient.mk (RingHom.ker Φ)) = Φ :=
      RingHom.ext fun x => RingHom.kerLift_mk Φ x
    rw [hc]
    exact hfin
  have heq : ringKrullDim (MvPowerSeries (Fin s.card) Co ⧸ RingHom.ker Φ) = ringKrullDim D := by
    let _ := (RingHom.kerLift Φ).toAlgebra
    have : Module.Finite (MvPowerSeries (Fin s.card) Co ⧸ RingHom.ker Φ) D := hfk
    have : Algebra.IsIntegral (MvPowerSeries (Fin s.card) Co ⧸ RingHom.ker Φ) D :=
      Algebra.IsIntegral.of_finite _ D
    exact ringKrullDim_eq_of_isIntegral (RingHom.kerLift_injective Φ)
  rw [heq, hdim] at hlt
  exact lt_irrefl _ (lt_of_lt_of_le hlt hS)

end LargeCharacteristic.Mixed

end
