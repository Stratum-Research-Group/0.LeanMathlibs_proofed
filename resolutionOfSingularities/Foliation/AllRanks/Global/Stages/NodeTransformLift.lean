import Foliation.AllRanks.Global.Stages.ZigzagStepStatements

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Resolution Polynomial

universe u

section Gen

theorem zigzag_trans' {T : Type u} [CommRing T] {A B C : PointedDatum.{u, u} T} (h1 : MoveZigzag A B) (h2 : MoveZigzag B C) :
    MoveZigzag A C := by
  induction h1 with
  | refl D _ => exact h2
  | head hD hm _ ih => exact MoveZigzag.head hD hm (ih h2)

theorem exists_mem_map_eq_unit_mul_of_map_eq_span {R T1 : Type u} [CommRing R] [CommRing T1] [IsLocalRing T1] [IsDomain T1] (φ : R →+* T1) (J : Ideal R)
    (g : T1) (hg : g ≠ 0) (h : J.map φ = Ideal.span {g}) : ∃ f ∈ J, ∃ z : T1, IsUnit z ∧ φ f = z * g := by
  by_contra hc
  push Not at hc
  have hle : J.map φ ≤ Ideal.span {g} * IsLocalRing.maximalIdeal T1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    have hf' : φ f ∈ Ideal.span {g} := h ▸ Ideal.mem_map_of_mem φ hf
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp hf'
    have hcm : c ∈ IsLocalRing.maximalIdeal T1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact hc f hf c hu hc'.symm
    show φ f ∈ Ideal.span {g} * IsLocalRing.maximalIdeal T1
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨c, hcm, by rw [← hc', mul_comm]⟩
  have hgm : g ∈ Ideal.span {g} * IsLocalRing.maximalIdeal T1 := hle (h ▸ Ideal.mem_span_singleton_self g)
  obtain ⟨c, hcm, hcg⟩ := Ideal.mem_span_singleton_mul.mp hgm
  have hu : IsUnit (1 - c) := by
    by_contra hn
    have h1 : (1 - c) ∈ IsLocalRing.maximalIdeal T1 := (IsLocalRing.mem_maximalIdeal _).mpr hn
    have : (1 : T1) ∈ IsLocalRing.maximalIdeal T1 := by
      have := Ideal.add_mem _ h1 hcm
      simpa using this
    exact (IsLocalRing.maximalIdeal.isMaximal T1).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  apply hg
  have : (1 - c) * g = 0 := by rw [sub_mul, one_mul, mul_comm c g, hcg, sub_self]
  exact (hu.mul_right_eq_zero).mp this

theorem idealOnClass_map_eq_of_hasSameZigzagInvariants {T : Type u} [CommRing T] [IsLocalRing T] (n0 : ℕ) (v : List ℚ) {D D' : PointedDatum.{u, u} T}
    (h : HasSameZigzagInvariants D D') (e : ℚ) : (idealOnClass n0 v D e).map D.π = (idealOnClass n0 v D' e).map D'.π := by
  unfold idealOnClass
  by_cases hD : EquivInvariantPair (D.n, D.Δ.invariantAt D.pointIdeal) (n0, v)
  · have hD' : EquivInvariantPair (D'.n, D'.Δ.invariantAt D'.pointIdeal) (n0, v) := equivInvariantPair_trans (equivInvariantPair_symm h.1) hD
    rw [if_pos hD, if_pos hD']
    exact h.2 e
  · have hD' : ¬ EquivInvariantPair (D'.n, D'.Δ.invariantAt D'.pointIdeal) (n0, v) := fun h' => hD (equivInvariantPair_trans h.1 h')
    rw [if_neg hD, if_neg hD', Ideal.map_top, Ideal.map_top]

end Gen

section Lift

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

abbrev localizationAtPrimeInclusion {B1 B2 : Subalgebra k E} (Q1 : Ideal B1) [Q1.IsPrime] (Q2 : Ideal B2) [Q2.IsPrime] (hB : B1 ≤ B2)
    (hQ : Q1 = Q2.comap (Subalgebra.inclusion hB).toRingHom) : Localization.AtPrime Q1 →+* Localization.AtPrime Q2 :=
  Localization.localRingHom Q1 Q2 (Subalgebra.inclusion hB).toRingHom hQ

theorem algebraMap_localization_ne_zero {B : Subalgebra k E} (Q : Ideal B) [Q.IsPrime] (x : B) (hx : (x : E) ≠ 0) :
    algebraMap B (Localization.AtPrime Q) x ≠ 0 := by
  intro h
  apply hx
  have hinj := IsLocalization.injective (Localization.AtPrime Q) (Ideal.primeCompl_le_nonZeroDivisors Q)
  have : x = 0 := hinj (by rw [h, _root_.map_zero])
  rw [this]; rfl

theorem zigzag_lift_weightedTransforms {T0 : Type u} [CommRing T0] [IsLocalRing T0] (B1 : Subalgebra k E) (Q1 : Ideal B1) [Q1.IsPrime]
    (ι1 : T0 →+* Localization.AtPrime Q1) [IsLocalHom ι1] (hNode : NodeTransformExists.{u}) (hMove : MoveTransformsJoin.{u})
    (n0 : ℕ) (v : List ℚ) (w N : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N) (hcov : HasChartInputCoverOnClass.{u} v w N)
    (tt : B1) (htt : (tt : E) ≠ 0) (I : Ideal T0)
    (hI : I.map ι1 = Ideal.span {algebraMap B1 (Localization.AtPrime Q1) tt ^ (w * N)})
    (u0 : List ℚ) (hu0 : InvariantLexLe u0 v) :
    ∀ {D D' : PointedDatum.{u, u} T0}, MoveZigzag D D' → (idealOnClass n0 v D' N).map D'.π = I →
      EquivInvariantPair (D'.n, D'.Δ.invariantAt D'.pointIdeal) (n0, u0) →
    ∃ U : Finset B1, (∀ x ∈ U, x ∉ Q1) ∧
      ∀ (B2 : Subalgebra k E) (Q2 : Ideal B2) [Q2.IsPrime] (hB : B1 ≤ B2)
        (hQ : Q1 = Q2.comap (Subalgebra.inclusion hB).toRingHom), IsNormalDomE B2 →
        (∀ x ∈ U, ∃ r ∈ B2, r ^ (w * N) = (x : E)) →
        ∀ (y y' : Localization.AtPrime Q2) (D1 D1' : PointedDatum.{u, u} (Localization.AtPrime Q2)),
          (∃ z, IsUnit z ∧ y = z * algebraMap B2 (Localization.AtPrime Q2) (Subalgebra.inclusion hB tt)) →
          (∃ z, IsUnit z ∧ y' = z * algebraMap B2 (Localization.AtPrime Q2) (Subalgebra.inclusion hB tt)) →
          D1.IsDatumWithIdealInKer → D1'.IsDatumWithIdealInKer →
          IsNodeTransform ((localizationAtPrimeInclusion Q1 Q2 hB hQ).comp ι1) n0 v w N D y D1 →
          IsNodeTransform ((localizationAtPrimeInclusion Q1 Q2 hB hQ).comp ι1) n0 v w N D' y' D1' → MoveZigzag D1 D1' := by
  classical
  intro D D' hz
  induction hz with
  | refl D hD =>
    intro _ _
    refine ⟨∅, by simp, ?_⟩
    intro B2 Q2 _ hB hQ _ _ y y' D1 D1' ⟨z1, hz1, hy⟩ ⟨z2, hz2, hy'⟩ hD1 hD1' ht ht'
    have hg0 := algebraMap_localization_ne_zero Q2 (Subalgebra.inclusion hB tt) htt
    refine hMove ((localizationAtPrimeInclusion Q1 Q2 hB hQ).comp ι1) inferInstance n0 v w N hw hN D D hD hD (Or.inr rfl) y y'
      (z2 * ↑hz1.unit⁻¹) (hz2.mul (hz1.unit⁻¹).isUnit) ?_ ?_ D1 D1' hD1 hD1' ht ht'
    · rw [hy, hy', mul_assoc z2, ← mul_assoc (↑hz1.unit⁻¹ : Localization.AtPrime Q2) z1, hz1.val_inv_mul, one_mul]
    · rw [hy]; exact mul_ne_zero hz1.ne_zero hg0
  | @head D D₂ D₃ hD hm hz ih =>
    intro hI3 hE3
    obtain ⟨U', hU', hU'ok⟩ := ih hI3 hE3
    have hc := hasSameZigzagInvariants_of_zigzag hz
    have hI2 : (idealOnClass n0 v D₂ N).map D₂.π = I := (idealOnClass_map_eq_of_hasSameZigzagInvariants n0 v hc N).trans hI3
    have hE2 : EquivInvariantPair (D₂.n, D₂.Δ.invariantAt D₂.pointIdeal) (n0, u0) := equivInvariantPair_trans hc.1 hE3
    have hD2 : D₂.IsDatumWithIdealInKer := ok_of_zigzag hz
    have hg1 : algebraMap B1 (Localization.AtPrime Q1) tt ^ (w * N) ≠ 0 :=
      pow_ne_zero _ (algebraMap_localization_ne_zero Q1 tt htt)
    have hmap : (idealOnClass n0 v D₂ N).map (ι1.comp D₂.π) =
        Ideal.span {algebraMap B1 (Localization.AtPrime Q1) tt ^ (w * N)} := by
      rw [← Ideal.map_map, hI2, hI]
    obtain ⟨F, hF, z, hzu, hFz⟩ := exists_mem_map_eq_unit_mul_of_map_eq_span (ι1.comp D₂.π) (idealOnClass n0 v D₂ N) _ hg1 hmap
    obtain ⟨⟨b, d⟩, hbd0⟩ := IsLocalization.mk'_surjective Q1.primeCompl z
    have hbd : IsLocalization.mk' (Localization.AtPrime Q1) b d = z := hbd0
    have hb : b ∉ Q1 := by
      have hu : IsUnit (algebraMap B1 (Localization.AtPrime Q1) b) := by
        rw [← IsLocalization.mk'_spec (Localization.AtPrime Q1) b d, hbd]
        exact hzu.mul (IsLocalization.map_units (Localization.AtPrime Q1) d)
      exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q1) Q1 b).mp hu
    have hd : (d : B1) ∉ Q1 := d.2
    refine ⟨insert b (insert (d : B1) U'), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with h | h
      · exact h ▸ hb
      rcases Finset.mem_insert.mp h with h | h
      · exact h ▸ hd
      exact hU' x h
    · intro B2 Q2 _ hB hQ hnorm hroots y y' D1 D1' ⟨z1, hz1, hy⟩ hy' hD1 hD1' ht ht'
      obtain ⟨rb, hrb, hrbe⟩ := hroots b (Finset.mem_insert_self _ _)
      obtain ⟨rd, hrd, hrde⟩ := hroots d (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have notQ2 : ∀ (x : B1) (r : E) (hr : r ∈ B2), x ∉ Q1 → r ^ (w * N) = (x : E) → (⟨r, hr⟩ : B2) ∉ Q2 := by
        intro x r hr hx hre hmem
        apply hx
        have h1 : (⟨r, hr⟩ : B2) ^ (w * N) ∈ Q2 := Ideal.pow_mem_of_mem Q2 hmem _ (by positivity)
        have h2 : (⟨r, hr⟩ : B2) ^ (w * N) = Subalgebra.inclusion hB x := Subtype.ext (by simpa using hre)
        rw [hQ, Ideal.mem_comap]
        rw [h2] at h1
        exact h1
      set ι2 := (localizationAtPrimeInclusion Q1 Q2 hB hQ).comp ι1 with hι2
      set g0 := algebraMap B2 (Localization.AtPrime Q2) (Subalgebra.inclusion hB tt) with hg0def
      have hg0 : g0 ≠ 0 := algebraMap_localization_ne_zero Q2 (Subalgebra.inclusion hB tt) htt
      set Rb := algebraMap B2 (Localization.AtPrime Q2) ⟨rb, hrb⟩ with hRbdef
      set Rd := algebraMap B2 (Localization.AtPrime Q2) ⟨rd, hrd⟩ with hRddef
      have hRb : IsUnit Rb :=
        (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q2) Q2 _).mpr (notQ2 b rb hrb hb hrbe)
      have hRd : IsUnit Rd :=
        (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q2) Q2 _).mpr (notQ2 d rd hrd hd hrde)
      have hpow : ∀ (x : B1) (r : E) (hr : r ∈ B2), r ^ (w * N) = (x : E) →
          algebraMap B2 (Localization.AtPrime Q2) ⟨r, hr⟩ ^ (w * N) =
            localizationAtPrimeInclusion Q1 Q2 hB hQ (algebraMap B1 (Localization.AtPrime Q1) x) := by
        intro x r hr hre
        rw [← _root_.map_pow, Localization.localRingHom_to_map]
        congr 1
        exact Subtype.ext (by simpa using hre)
      have hA : localizationAtPrimeInclusion Q1 Q2 hB hQ z * Rd ^ (w * N) = Rb ^ (w * N) := by
        rw [hRbdef, hRddef, hpow b rb hrb hrbe, hpow d rd hrd hrde, ← _root_.map_mul, ← hbd,
          IsLocalization.mk'_spec]
      have hg0e : g0 ^ (w * N) = localizationAtPrimeInclusion Q1 Q2 hB hQ (algebraMap B1 (Localization.AtPrime Q1) tt ^ (w * N)) := by
        rw [_root_.map_pow, hg0def, Localization.localRingHom_to_map]; rfl
      set y₂ := Rb * ↑hRd.unit⁻¹ * g0 with hy₂def
      have hy2e : y₂ ^ (w * N) = ι2 (D₂.π F) := by
        have e1 : ι2 (D₂.π F) = localizationAtPrimeInclusion Q1 Q2 hB hQ z * g0 ^ (w * N) := by
          rw [hg0e, ← _root_.map_mul, ← hFz]; rfl
        rw [e1, hy₂def, mul_pow, mul_pow, ← hA]
        have : Rd ^ (w * N) * (↑hRd.unit⁻¹ : Localization.AtPrime Q2) ^ (w * N) = 1 := by
          rw [← mul_pow, hRd.mul_val_inv, one_pow]
        calc localizationAtPrimeInclusion Q1 Q2 hB hQ z * Rd ^ (w * N) * (↑hRd.unit⁻¹ : Localization.AtPrime Q2) ^ (w * N) * g0 ^ (w * N)
            = localizationAtPrimeInclusion Q1 Q2 hB hQ z * (Rd ^ (w * N) * (↑hRd.unit⁻¹ : Localization.AtPrime Q2) ^ (w * N)) * g0 ^ (w * N) := by
              ring
          _ = _ := by rw [this, mul_one]
      have hy2ne : y₂ ≠ 0 := mul_ne_zero (mul_ne_zero hRb.ne_zero (hRd.unit⁻¹).isUnit.ne_zero) hg0
      have hFne : ι2 (D₂.π F) ≠ 0 := by rw [← hy2e]; exact pow_ne_zero _ hy2ne
      have hgen : ∀ f ∈ idealOnClass n0 v D₂ N, ι2 (D₂.π f) ∈ Ideal.span {ι2 (D₂.π F)} := by
        intro f hf
        have hf1 : (ι1.comp D₂.π) f ∈ Ideal.span {algebraMap B1 (Localization.AtPrime Q1) tt ^ (w * N)} :=
          hmap ▸ Ideal.mem_map_of_mem _ hf
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hf1
        refine Ideal.mem_span_singleton'.mpr ⟨localizationAtPrimeInclusion Q1 Q2 hB hQ (c * ↑hzu.unit⁻¹), ?_⟩
        have : ι1 (D₂.π f) = c * ↑hzu.unit⁻¹ * ι1 (D₂.π F) := by
          have hFz' : ι1 (D₂.π F) = z * algebraMap B1 (Localization.AtPrime Q1) tt ^ (w * N) := hFz
          rw [hFz', mul_assoc c, ← mul_assoc (↑hzu.unit⁻¹ : Localization.AtPrime Q1) z, hzu.val_inv_mul, one_mul]
          exact hc.symm
        show localizationAtPrimeInclusion Q1 Q2 hB hQ (c * ↑hzu.unit⁻¹) * localizationAtPrimeInclusion Q1 Q2 hB hQ (ι1 (D₂.π F)) = localizationAtPrimeInclusion Q1 Q2 hB hQ (ι1 (D₂.π f))
        rw [← _root_.map_mul, this]
      obtain ⟨D1₂, hD1₂, htr₂⟩ := hNode B2 Q2 hnorm ι2 inferInstance n0 v w N hw hN hcov D₂ hD2 u0 hu0 hE2 F hF
        hFne hgen y₂ hy2e
      have z1 : MoveZigzag D1 D1₂ := by
        refine hMove ι2 inferInstance n0 v w N hw hN D D₂ hD hD2 (Or.inl hm) y y₂
          (Rb * ↑hRd.unit⁻¹ * ↑hz1.unit⁻¹)
          ((hRb.mul (hRd.unit⁻¹).isUnit).mul (hz1.unit⁻¹).isUnit) ?_ ?_ D1 D1₂ hD1 hD1₂ ht htr₂
        · rw [hy, hy₂def, mul_assoc (Rb * ↑hRd.unit⁻¹), ← mul_assoc (↑hz1.unit⁻¹ : Localization.AtPrime Q2) z1,
            hz1.val_inv_mul, one_mul]
        · rw [hy]; exact mul_ne_zero hz1.ne_zero hg0
      have z2 : MoveZigzag D1₂ D1' :=
        hU'ok B2 Q2 hB hQ hnorm (fun x hx => hroots x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
          y₂ y' D1₂ D1' ⟨Rb * ↑hRd.unit⁻¹, hRb.mul (hRd.unit⁻¹).isUnit, rfl⟩ hy' hD1₂ hD1' htr₂ ht'
      exact zigzag_trans' z1 z2

end Lift

end Foliation.AllRanks.Global.Stages

end
