import LargeCharacteristic.Invariant.TaySplit
import LargeCharacteristic.Invariant.TaySeparable
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Foundations.GaugeACC

noncomputable section

namespace LargeCharacteristic

open scoped ENNReal

section Expand

variable {ζ ϑ K L : Type*} [CommRing K] [CommRing L]

def riTayExpand (φ : MvPowerSeries ϑ K →+* L) : MvPowerSeries (ζ ⊕ ϑ) K →+* MvPowerSeries ζ L :=
  (MvPowerSeries.map φ).comp (riTaySplit ζ ϑ K)

theorem riTayExpand_X_inl (φ : MvPowerSeries ϑ K →+* L) (z : ζ) :
    riTayExpand φ (MvPowerSeries.X (Sum.inl z)) = MvPowerSeries.X z := by
  simp [riTayExpand, riTaySplit_X_inl, MvPowerSeries.map_X]

theorem riTayExpand_rename_inr (φ : MvPowerSeries ϑ K →+* L) (h : MvPowerSeries ϑ K) :
    riTayExpand (ζ := ζ) φ (MvPowerSeries.rename (Function.Embedding.inr : ϑ ↪ ζ ⊕ ϑ) h) =
      MvPowerSeries.C (φ h) := by
  simp [riTayExpand, riTaySplit_rename_inr, MvPowerSeries.map_C]

theorem riTayExpand_mem_span (φ : MvPowerSeries ϑ K →+* L) {g : MvPowerSeries (ζ ⊕ ϑ) K}
    (hg : g ∈ Ideal.span (Set.range fun z : ζ => (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ ϑ) K))) :
    riTayExpand φ g ∈ Ideal.span (Set.range (MvPowerSeries.X : ζ → MvPowerSeries ζ L)) := by
  have h := Ideal.mem_map_of_mem (riTayExpand φ) hg
  rw [Ideal.map_span, ← Set.range_comp] at h
  convert h using 3
  funext z
  exact (riTayExpand_X_inl φ z).symm

theorem riTayExpand_linearPart {K L : Type*} [Field K] [Field L] (φ : MvPowerSeries ϑ K →+* L)
    (g : MvPowerSeries (ζ ⊕ ϑ) K) (z : ζ) :
    linearPart (riTayExpand φ g) z =
      φ (MvPowerSeries.coeff (Finsupp.single z 1) (riTaySplit ζ ϑ K g)) := by
  simp [linearPart, riTayExpand, MvPowerSeries.coeff_map]

theorem riTaySplit_constantCoeff_linear (g : MvPowerSeries (ζ ⊕ ϑ) K) (z : ζ) :
    MvPowerSeries.constantCoeff (MvPowerSeries.coeff (Finsupp.single z 1) (riTaySplit ζ ϑ K g)) =
      MvPowerSeries.coeff (Finsupp.single (Sum.inl z) 1) g := by
  have he : Finsupp.sumFinsuppAddEquivProdFinsupp.symm (Finsupp.single z 1, (0 : ϑ →₀ ℕ)) =
      Finsupp.single (Sum.inl z : ζ ⊕ ϑ) 1 := by
    rw [riTaySplit_symm_eq_iff]
    constructor
    · ext x
      simp
    · ext x
      simp
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, riTaySplit_coeff, he]

end Expand

section TaylorOldVariables

variable {p : ℕ}

theorem riTay_isTaylorMap_comp {R τ τ' ι : Type*} [CommRing R] {b : ι → R} {s : Set ι}
    {u : s → τ} {u' : s → τ'} {T : R →+* MvPowerSeries τ R} (hT : IsTaylorMap b s u T)
    (φ : MvPowerSeries τ R →+* MvPowerSeries τ' R)
    (hcc : ∀ x, MvPowerSeries.constantCoeff (φ x) = MvPowerSeries.constantCoeff x)
    (hC : ∀ c, φ (MvPowerSeries.C c) = MvPowerSeries.C c)
    (hX : ∀ i, φ (MvPowerSeries.X (u i)) = MvPowerSeries.X (u' i)) :
    IsTaylorMap b s u' (φ.comp T) where
  constantCoeff_apply x := by rw [RingHom.comp_apply, hcc, hT.constantCoeff_apply]
  apply_of_mem i hi := by rw [RingHom.comp_apply, hT.apply_of_mem i hi, map_add, hC, hX]
  apply_of_not_mem i hi := by rw [RingHom.comp_apply, hT.apply_of_not_mem i hi, hC]

variable {ζ ϑ ι R : Type*} [CommRing R] {b : ι → R} {s : Set ι} {u : s → ϑ}
  {T : R →+* MvPowerSeries (ζ ⊕ ϑ) R}

omit [CommRing R] in
theorem riTay_killCompl_constantCoeff {R : Type*} [CommRing R] (x : MvPowerSeries (ζ ⊕ ϑ) R) :
    MvPowerSeries.constantCoeff
        (MvPowerSeries.killCompl (Function.Embedding.inr : ϑ ↪ ζ ⊕ ϑ) x) =
      MvPowerSeries.constantCoeff x := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_killCompl]
  simp

theorem riTay_isTaylorMap_killCompl (hT : IsTaylorMap b s (fun i => Sum.inr (u i)) T) :
    IsTaylorMap b s u
      ((MvPowerSeries.killCompl (Function.Embedding.inr : ϑ ↪ ζ ⊕ ϑ)).toRingHom.comp T) :=
  riTay_isTaylorMap_comp hT _ riTay_killCompl_constantCoeff
    (fun c => MvPowerSeries.killCompl_C c)
    (fun i => MvPowerSeries.killCompl_X (e := (Function.Embedding.inr : ϑ ↪ ζ ⊕ ϑ)) (u i))

theorem riTay_taylor_eq_rename [Fact p.Prime] [CharP R p] (hb : IsPGenerating p b)
    (hT : IsTaylorMap b s (fun i => Sum.inr (u i)) T) (c : R) :
    T c = MvPowerSeries.rename (Function.Embedding.inr : ϑ ↪ ζ ⊕ ϑ)
      (MvPowerSeries.killCompl (Function.Embedding.inr : ϑ ↪ ζ ⊕ ϑ) (T c)) := by
  have h2 := riTay_isTaylorMap_comp (riTay_isTaylorMap_killCompl hT)
    (MvPowerSeries.rename (Function.Embedding.inr : ϑ ↪ ζ ⊕ ϑ)).toRingHom
    (fun x => MvPowerSeries.constantCoeff_rename _ x) (fun c => MvPowerSeries.rename_C _ c)
    (u' := fun i => Sum.inr (u i)) (fun i => MvPowerSeries.rename_X _ (u i))
  have := hT.ext hb h2
  exact RingHom.congr_fun this c

end TaylorOldVariables

section Centre

variable {ζ ϑ ϑ' : Type*} [Fintype ζ] [Fintype ϑ] [Fintype ϑ'] {K : Type*} [Field K]

theorem riTay_linearPart_inr_eq_zero {g : MvPowerSeries (ζ ⊕ ϑ) K}
    (hg : g ∈ Ideal.span (Set.range fun z : ζ => (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ ϑ) K)))
    (x : ϑ) : linearPart g (Sum.inr x) = 0 := by
  classical
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hg
  simp [linearPart, map_sum, MonicSystem.riTay_coeff_single_mul_X]

theorem riTay_linearPart_linear (a : ζ → K) (z : ζ) :
    linearPart (∑ z', MvPowerSeries.C (a z') * (MvPowerSeries.X z' : MvPowerSeries ζ K)) z = a z := by
  classical
  simp only [linearPart, map_sum]
  rw [Finset.sum_eq_single z]
  · rw [MonicSystem.riTay_coeff_single_mul_X, if_pos rfl, MvPowerSeries.constantCoeff_C]
  · intro z' _ hz'
    rw [MonicSystem.riTay_coeff_single_mul_X, if_neg hz']
  · simp

end Centre

section CentreExpand

variable {ζ ϑ ϑ' : Type*} [Fintype ζ] [Fintype ϑ] [Fintype ϑ'] {K : Type*} [Field K]

abbrev riTayFracExpand (eϑ : ϑ ≃ ϑ') :
    MvPowerSeries (ζ ⊕ ϑ) K →+* MvPowerSeries ζ (FractionRing (MvPowerSeries ϑ' K)) :=
  riTayExpand ((algebraMap (MvPowerSeries ϑ' K) (FractionRing (MvPowerSeries ϑ' K))).comp
    (MvPowerSeries.renameEquiv K eϑ).toRingHom)

theorem riTay_exists_centre_expand (eϑ : ϑ ≃ ϑ') (v : Centre (ζ ⊕ ϑ) K)
    (hplus : ∀ t, 0 < v.w t → v.Y t ∈ Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ ϑ) K))) :
    ∃ v'' : Centre ζ (FractionRing (MvPowerSeries ϑ' K)),
      (∀ z, v''.w z = 0 ∨ ∃ t, v''.w z = v.w t) ∧
      (∀ {N : ℕ} (g : Gauge N), Fintype.card (ζ ⊕ ϑ) ≤ N → g.psi v''.w = g.psi v.w) ∧
      ∀ a x, x ∈ v.ideal a → riTayFracExpand eϑ x ∈ v''.ideal a := by
  classical
  set S := MvPowerSeries ϑ' K with hS
  set Fr := FractionRing S with hFr
  set E := riTayFracExpand (ζ := ζ) (K := K) eϑ with hE
  let P := {t // 0 < v.w t}
  let m0 : P → ζ → K := fun t z => linearPart (v.Y t) (Sum.inl z)
  have hm0 : LinearIndependent K m0 := by
    rw [Fintype.linearIndependent_iff]
    intro a ha t
    have hYP := v.isParameters.linearIndependent.comp (Subtype.val : P → ζ ⊕ ϑ)
      Subtype.val_injective
    rw [Fintype.linearIndependent_iff] at hYP
    refine hYP a ?_ t
    funext y
    rcases y with z | x
    · have := congrFun ha z
      simpa [Finset.sum_apply, m0] using this
    · simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [riTay_linearPart_inr_eq_zero (hplus _ t'.2), mul_zero]
  set Ext := Module.Basis.sumExtendIndex hm0
  let β0 := Module.Basis.sumExtend hm0
  have hβ0 : ∀ t, β0 (Sum.inl t) = m0 t := fun t => by
    simp only [β0, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
    rfl
  have hfin : Finite (P ⊕ Ext) := Module.Finite.finite_basis β0
  have : Finite Ext := Finite.of_injective (Sum.inr : Ext → P ⊕ Ext) Sum.inr_injective
  let _ : Fintype Ext := Fintype.ofFinite Ext
  have hcardeq : Fintype.card (P ⊕ Ext) = Fintype.card ζ := by
    rw [← Module.finrank_eq_card_basis β0, Module.finrank_fintype_fun_eq_card]
  let eq : P ⊕ Ext ≃ ζ := Fintype.equivOfCardEq hcardeq
  let φ : MvPowerSeries ϑ K →+* Fr :=
    (algebraMap S Fr).comp (MvPowerSeries.renameEquiv K eϑ).toRingHom
  let ιK : K →+* Fr := (algebraMap S Fr).comp MvPowerSeries.C
  let Yf : P ⊕ Ext → MvPowerSeries ζ Fr := Sum.elim (fun t => E (v.Y t))
    (fun x => ∑ z', MvPowerSeries.C (ιK (β0 (Sum.inr x) z')) * MvPowerSeries.X z')
  let wf : P ⊕ Ext → ℝ := Sum.elim (fun t => v.w t) 0

  let A : Matrix ζ ζ S := Matrix.of fun z z' => Sum.elim
    (fun t : P => MvPowerSeries.renameEquiv K eϑ
      (MvPowerSeries.coeff (Finsupp.single z' 1) (riTaySplit ζ ϑ K (v.Y t))))
    (fun x : Ext => MvPowerSeries.C (β0 (Sum.inr x) z')) (eq.symm z)
  have hAlin : ∀ z z', (algebraMap S Fr).mapMatrix A z z' = linearPart (Yf (eq.symm z)) z' := by
    intro z z'
    rcases hz : eq.symm z with t | x
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply, hz, Sum.elim_inl, Yf,
        hE, riTayFracExpand, riTayExpand_linearPart]
      rfl
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply, hz, Sum.elim_inr, Yf,
        riTay_linearPart_linear]
      rfl
  have hA0 : ∀ z z', MvPowerSeries.constantCoeff (A z z') = β0 (eq.symm z) z' := by
    intro z z'
    rcases hz : eq.symm z with t | x
    · simp only [A, Matrix.of_apply, hz, Sum.elim_inl, hβ0, m0]
      have hcc : ∀ h : MvPowerSeries ϑ K, MvPowerSeries.constantCoeff
          (MvPowerSeries.renameEquiv K eϑ h) = MvPowerSeries.constantCoeff h :=
        fun h => MvPowerSeries.constantCoeff_rename _ h
      rw [hcc, riTaySplit_constantCoeff_linear]
      rfl
    · simp [A, hz]
  have hdet0 : IsUnit (A.map MvPowerSeries.constantCoeff).det := by
    have hrows : LinearIndependent K (fun z => β0 (eq.symm z)) :=
      β0.linearIndependent.comp _ eq.symm.injective
    have hmat : A.map MvPowerSeries.constantCoeff = Matrix.of fun z z' => β0 (eq.symm z) z' := by
      ext z z'
      simp only [Matrix.map_apply, hA0, Matrix.of_apply]
    rw [hmat, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
    exact hrows
  have hdetS : IsUnit A.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    exact hdet0
  have hdetF : IsUnit ((algebraMap S Fr).mapMatrix A).det := by
    rw [← RingHom.map_det]
    exact hdetS.map _
  have hlinF : LinearIndependent Fr ((algebraMap S Fr).mapMatrix A).row := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    exact hdetF
  let Y'' : ζ → MvPowerSeries ζ Fr := fun z => Yf (eq.symm z)
  have hpar : IsParameters Y'' := by
    refine ⟨fun z => ?_, ?_⟩
    · rcases hz : eq.symm z with t | x
      · have h1 := riTayExpand_mem_span ((algebraMap (MvPowerSeries ϑ' K)
          (FractionRing (MvPowerSeries ϑ' K))).comp (MvPowerSeries.renameEquiv K eϑ).toRingHom)
          (hplus _ t.2)
        simp only [Y'', hz, Yf, Sum.elim_inl]
        refine (Ideal.span_le.2 ?_) h1
        rintro _ ⟨z, rfl⟩
        exact X_mem_seriesMaximalIdeal z
      · simp only [Y'', hz, Yf, Sum.elim_inr]
        exact Ideal.sum_mem _ fun z' _ => Ideal.mul_mem_left _ _ (X_mem_seriesMaximalIdeal z')
    · have hfun : (fun z => linearPart (Y'' z)) = ((algebraMap S Fr).mapMatrix A).row := by
        funext z z'
        exact (hAlin z z').symm
      rw [hfun]
      exact hlinF
  have hwf : ∀ y, 0 ≤ wf y := by
    rintro (t | x)
    · exact v.nonneg _
    · exact le_rfl
  let v'' : Centre ζ Fr := ⟨Y'', fun z => wf (eq.symm z), hpar, fun z => hwf _⟩
  have hwzero : ∀ t : {t // ¬ 0 < v.w t}, v.w t = 0 := fun t =>
    le_antisymm (not_lt.1 t.2) (v.nonneg _)
  refine ⟨v'', fun z => ?_, fun {N} g hN => ?_, fun a x hx => ?_⟩
  · rcases hz : eq.symm z with t | x
    · exact Or.inr ⟨t, by simp [v'', hz, wf]⟩
    · exact Or.inl (by simp [v'', hz, wf])
  · have hP : Fintype.card P + Fintype.card Ext ≤ N := by
      rw [← Fintype.card_sum, hcardeq]
      rw [Fintype.card_sum] at hN
      omega
    have h1 : g.psi v''.w = g.psi (fun t : P => v.w t) := by
      change g.psi (wf ∘ eq.symm) = _
      rw [g.psi_comp_equiv eq.symm wf]
      exact g.psi_sum_elim_zero (fun t => v.nonneg _) hP
    have h2 : g.psi v.w = g.psi (fun t : P => v.w t) := by
      rw [← g.psi_comp_equiv (Equiv.sumCompl fun t => 0 < v.w t) v.w]
      have he : v.w ∘ (Equiv.sumCompl fun t => 0 < v.w t) =
          Sum.elim (fun t : P => v.w t) (0 : {t // ¬ 0 < v.w t} → ℝ) := by
        funext y
        rcases y with t | t
        · rfl
        · simp [hwzero t]
      rw [he]
      refine g.psi_sum_elim_zero (fun t => v.nonneg _) ?_
      rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl fun t => 0 < v.w t)]
      exact hN
    rw [h1, h2]
  · have hle : v.ideal a ≤ (v''.ideal a).comap E := by
      rw [Centre.ideal, Ideal.span_le]
      rintro _ ⟨bb, hbb, rfl⟩
      let b'' : ζ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun z =>
        Sum.elim (fun t : P => bb t) (fun _ => 0) (eq.symm z)
      have hmon : familyMonomial v''.Y b'' = ∏ t : P, E (v.Y t) ^ bb t := by
        simp only [familyMonomial]
        rw [← eq.prod_comp]
        simp [Fintype.prod_sum_type, v'', Y'', Yf, b'']
      have hsplit : E (familyMonomial v.Y bb) =
          (∏ t : P, E (v.Y t) ^ bb t) * ∏ t : {t // ¬ 0 < v.w t}, E (v.Y t) ^ bb t := by
        simp only [familyMonomial, map_prod, map_pow]
        exact (Fintype.prod_subtype_mul_prod_subtype _ _).symm
      have hwt : exponentWeight v.w bb = exponentWeight v''.w b'' := by
        simp only [exponentWeight]
        rw [← Fintype.sum_subtype_add_sum_subtype (fun t => 0 < v.w t)]
        have h0 : ∑ t : {t // ¬ 0 < v.w t}, (bb t : ℝ) * v.w t = 0 :=
          Finset.sum_eq_zero fun t _ => by rw [hwzero t, mul_zero]
        rw [h0, add_zero, ← eq.sum_comp]
        simp only [Fintype.sum_sum_type, v'', wf, b'', Equiv.symm_apply_apply,
          Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, CharP.cast_eq_zero]
        exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
      rw [SetLike.mem_coe, Ideal.mem_comap, hsplit, ← hmon]
      exact Ideal.mul_mem_right _ _ (v''.familyMonomial_mem_ideal (hwt ▸ hbb))
    exact hle hx

end CentreExpand

namespace MonicSystem

universe u

variable {p N : ℕ} [Fact p.Prime] {ζ ι : Type*} {k : Type u} [Fintype ζ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries ζ k) ι)

theorem riTay_inv_le_of_plus_mem_span [NeZero N] [Finite ι] {β σ' : Type*} {K : Type u} [Field K]
    [CharP K p] {j : k →+* K} {b : β → k} {s : Set β} [Fintype s] [Fintype σ']
    {θ : MvPowerSeries ζ k →+* MvPowerSeries (ζ ⊕ (s ⊕ σ')) K} (hθ : IsTayMap p j b s θ)
    (g : Gauge N) (hg : g.Good p) (hcard : Fintype.card (ζ ⊕ (s ⊕ σ')) ≤ N)
    {c : ι → MvPowerSeries (ζ ⊕ (s ⊕ σ')) K} {v : Centre (ζ ⊕ (s ⊕ σ')) K}
    (hadm : (F.map θ).Admissible c v)
    (hplus : ∀ t, 0 < v.w t → v.Y t ∈ Ideal.span (Set.range fun z : ζ =>
      (MvPowerSeries.X (Sum.inl z) : MvPowerSeries (ζ ⊕ (s ⊕ σ')) K))) :
    F.inv g ≤ ENNReal.ofReal (g.psi v.w) := by
  classical
  let eϑ : (s ⊕ σ') ≃ Fin (Fintype.card (s ⊕ σ')) := Fintype.equivFin _
  obtain ⟨v'', hw'', hpsi, hI⟩ := riTay_exists_centre_expand (ζ := ζ) eϑ v hplus
  obtain ⟨T, hT, hθC⟩ := hθ.exists_taylor
  have hT' : IsTaylorMap b s (fun i => Sum.inr (Sum.inl i : s ⊕ σ')) T := hT
  have hT0 := riTay_isTaylorMap_killCompl (u := fun i => (Sum.inl i : s ⊕ σ')) hT'
  have hT1 := riTay_isTaylorMap_comp hT0 (MvPowerSeries.renameEquiv k eϑ).toRingHom
    (u' := fun i => eϑ (Sum.inl i))
    (fun x => MvPowerSeries.constantCoeff_rename _ x) (fun c => MvPowerSeries.rename_C _ c)
    (fun i => MvPowerSeries.rename_X _ _)
  set S := MvPowerSeries (Fin (Fintype.card (s ⊕ σ'))) K with hS
  set Fr := FractionRing S with hFr
  set E := riTayFracExpand (ζ := ζ) (K := K) eϑ with hE
  set T1 := (MvPowerSeries.renameEquiv k eϑ).toRingHom.comp
    ((MvPowerSeries.killCompl (Function.Embedding.inr : (s ⊕ σ') ↪ ζ ⊕ (s ⊕ σ'))).toRingHom.comp T)
    with hT1def
  let jF : k →+* Fr := (algebraMap S Fr).comp ((MvPowerSeries.map j).comp T1)
  have hCinj : Function.Injective (MvPowerSeries.C : K →+* S) := fun x y h => by
    simpa using congrArg MvPowerSeries.constantCoeff h
  have : CharP S p := charP_of_injective_ringHom hCinj p
  have : CharP Fr p := charP_of_injective_algebraMap (IsFractionRing.injective S Fr) p
  have hjF : IsPSeparable p jF := riTay_isPSeparable_taylor hθ.isPBasis j hθ.isPIndependent_compl
    (fun a b h => Sum.inl_injective (eϑ.injective h)) hT1
  have hζ : Fintype.card ζ ≤ N := by
    rw [Fintype.card_sum] at hcard
    omega

  have hEθ : E.comp θ = MvPowerSeries.map jF := by
    have hI : ∀ z, (MvPowerSeries.X z : MvPowerSeries ζ Fr) ∈
        Ideal.span (Set.range (MvPowerSeries.X : ζ → MvPowerSeries ζ Fr)) :=
      fun z => Ideal.subset_span ⟨z, rfl⟩
    obtain ⟨Φ, -, huniq⟩ := substitution_existsUnique (σ := ζ) (k := k)
      ((MvPowerSeries.C).comp jF) (Ideal.span (Set.range (MvPowerSeries.X : ζ → MvPowerSeries ζ Fr)))
      MvPowerSeries.X hI
    have hcont : ∀ f : MvPowerSeries ζ k →+* MvPowerSeries ζ Fr,
        (∀ g ∈ seriesMaximalIdeal ζ k, f g ∈ Ideal.span (Set.range (MvPowerSeries.X :
          ζ → MvPowerSeries ζ Fr))) → ∀ n : ℕ, (seriesMaximalIdeal ζ k ^ n).map f ≤
            Ideal.span (Set.range (MvPowerSeries.X : ζ → MvPowerSeries ζ Fr)) ^ n := by
      intro f hf n
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hf) n
    rw [huniq (E.comp θ) ⟨?_, ?_, ?_⟩, huniq (MvPowerSeries.map jF) ⟨?_, ?_, ?_⟩]
    · ext1 a
      simp [MvPowerSeries.map_C]
    · intro z
      simp [MvPowerSeries.map_X]
    · refine hcont _ fun g hg => ?_
      have h1 := Ideal.mem_map_of_mem (MvPowerSeries.map jF)
        (riTay_seriesMaximalIdeal_le_span (σ := ζ) (k := k) hg)
      rw [Ideal.map_span, ← Set.range_comp] at h1
      convert h1 using 3
      funext z
      simp [MvPowerSeries.map_X]
    · ext1 a
      simp only [RingHom.comp_apply, hθC]
      rw [riTay_taylor_eq_rename hθ.isPBasis.isPGenerating hT' a, ← MvPowerSeries.rename_map,
        hE, riTayFracExpand, riTayExpand_rename_inr]
      simp only [jF, T1, RingHom.comp_apply]
      exact congrArg (fun x => (MvPowerSeries.C (algebraMap S Fr x) : MvPowerSeries ζ Fr))
        (MvPowerSeries.rename_map (⇑eϑ) j _)
    · intro z
      simp [hθ.apply_X, hE, riTayExpand_X_inl]
    · refine hcont _ fun g hg => ?_
      rw [RingHom.comp_apply, hE]
      exact riTayExpand_mem_span _ (riTay_map_mem_span hθ (mem_seriesMaximalIdeal.1 hg))
  have hadm'' : (F.map (MvPowerSeries.map jF)).Admissible (fun i => E (c i)) v'' := by
    refine ⟨fun z => ?_, fun i l hl1 hl => ?_⟩
    · rcases hw'' z with h0 | ⟨t, ht⟩
      · rw [h0]
        exact zero_le_one
      · rw [ht]
        exact hadm.1 t
    · have hm := hI l _ (hadm.2 i l hl1 hl)
      simp only [map_f, map_deg] at hm ⊢
      rw [← hEθ, ← Polynomial.map_map, ← Polynomial.map_taylor, Polynomial.coeff_map]
      exact hm
  calc F.inv g = (F.map (MvPowerSeries.map jF)).inv g :=
        (F.inv_map_of_isPSeparable g hg hζ jF hjF).symm
    _ ≤ ENNReal.ofReal (g.psi v''.w) := (F.map (MvPowerSeries.map jF)).inv_le g hadm''
    _ = ENNReal.ofReal (g.psi v.w) := by rw [hpsi g hcard]

end MonicSystem

end LargeCharacteristic

end
