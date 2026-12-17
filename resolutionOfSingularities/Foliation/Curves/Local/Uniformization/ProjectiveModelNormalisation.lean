import Foliation.Curves.Local.Uniformization.ProjectiveModelCentres
import Foliation.Compat.Algebra.NormalizationFinite

universe u

namespace Foliation.Curves.Local.Uniformization

open Statement.RankOne

section Piece

variable (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]

def affinePieceOfSet (Y : Set F) (y : F) : Subalgebra k F := Algebra.adjoin k ((fun z => z / y) '' Y)

variable {k}

theorem div_mem_affinePieceOfSet {Y : Set F} {y z : F} (hz : z ∈ Y) : z / y ∈ affinePieceOfSet k Y y :=
  Algebra.subset_adjoin ⟨z, hz, rfl⟩

theorem isIntegral_of_coeff_mem {A : Subalgebra k F} {p : Polynomial F} (hp : p.Monic) {x : F}
    (hx : Polynomial.aeval x p = 0) (hc : ∀ i, p.coeff i ∈ A) : IsIntegral A x := by
  have := isIntegral_mul_of_coeff (b := 1) hp hx (fun i _ => by simpa using hc i)
  simpa using this

theorem isIntegral_of_coeff_mem_subring {A : Subring F} {p : Polynomial F} (hp : p.Monic) {x : F}
    (hx : Polynomial.aeval x p = 0) (hc : ∀ i, p.coeff i ∈ A) : IsIntegral A x := by
  have hlift : p ∈ Polynomial.lifts (algebraMap A F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q', hq'map, -, hq'monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hp
  refine ⟨q', hq'monic, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq'map]
  exact hx

theorem exists_monic_coeff_mem_of_isIntegral {A : Subalgebra k F} {x : F} (hx : IsIntegral A x) :
    ∃ p : Polynomial F, p.Monic ∧ Polynomial.aeval x p = 0 ∧ ∀ i, p.coeff i ∈ A := by
  obtain ⟨p, hpm, hpx⟩ := hx
  refine ⟨p.map (algebraMap A F), hpm.map _, ?_, fun i => ?_⟩
  · rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]; exact hpx
  · rw [Polynomial.coeff_map]; exact (p.coeff i).2

theorem isIntegral_of_le_subalgebra {A B : Subalgebra k F} (hAB : A ≤ B) {x : F} (hx : IsIntegral A x) :
    IsIntegral B x := by
  obtain ⟨p, hpm, hpx, hc⟩ := exists_monic_coeff_mem_of_isIntegral hx
  exact isIntegral_of_coeff_mem hpm hpx (fun i => hAB (hc i))

theorem isIntegral_trans_subalgebra {A B : Subalgebra k F} (hB : ∀ b ∈ B, IsIntegral A b) {x : F}
    (hx : IsIntegral B x) : IsIntegral A x := by
  obtain ⟨p, hpm, hpx, hc⟩ := exists_monic_coeff_mem_of_isIntegral hx
  have hC : IsIntegral (integralClosure A F) x := by
    have hlift : p ∈ Polynomial.lifts (algebraMap (integralClosure A F) F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      exact ⟨⟨_, hB _ (hc i)⟩, rfl⟩
    obtain ⟨q', hq'map, -, hq'monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hpm
    refine ⟨q', hq'monic, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq'map]
    exact hpx
  let C := integralClosure A F
  letI : CommRing A := A.toCommRing
  letI : CommRing C := C.toCommRing
  letI aRC : Algebra A C := C.algebra
  letI aCF : Algebra C F := C.toAlgebra
  letI aRF : Algebra A F := A.toAlgebra
  letI : @IsScalarTower A C F aRC.toSMul aCF.toSMul aRF.toSMul :=
    @IsScalarTower.of_algebraMap_eq A C F A.toCommSemiring C.toCommSemiring
      inferInstance aRC aCF aRF (fun _ => rfl)
  letI : Algebra.IsIntegral A C := integralClosure.algebraIsIntegral
  exact isIntegral_trans (R := A) (A := C) x hC

theorem mem_valuationSubring_of_isIntegral {A : Subalgebra k F} (V : ValuationSubring F)
    (hAV : ∀ a ∈ A, a ∈ V) {x : F} (hx : IsIntegral A x) : x ∈ V := by
  obtain ⟨p, hpm, hpx, hc⟩ := exists_monic_coeff_mem_of_isIntegral hx
  have : IsIntegral V.toLocalSubring.toSubring x :=
    isIntegral_of_coeff_mem_subring hpm hpx (fun i => hAV _ (hc i))
  exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring this

theorem exists_mul_pow_ratio_mem_affinePieceOfSet {Y : Set F} {y0 y1 : F} (h0 : y0 ≠ 0) (h1 : y1 ≠ 0) (hy1 : y1 ∈ Y) {a : F}
    (ha : a ∈ affinePieceOfSet k Y y1) : ∃ D, ∀ h, D ≤ h → a * (y1 / y0) ^ h ∈ affinePieceOfSet k Y y0 := by
  have hr : y1 / y0 ∈ affinePieceOfSet k Y y0 := div_mem_affinePieceOfSet hy1
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨1, fun h hh => ?_⟩
    obtain ⟨e, rfl⟩ : ∃ e, h = 1 + e := ⟨h - 1, by omega⟩
    have : z / y1 * (y1 / y0) ^ (1 + e) = z / y0 * (y1 / y0) ^ e := by
      rw [pow_add, pow_one]; field_simp
    rw [this]; exact (affinePieceOfSet k Y y0).mul_mem (div_mem_affinePieceOfSet hz) ((affinePieceOfSet k Y y0).pow_mem hr _)
  | algebraMap c =>
    exact ⟨0, fun h _ => (affinePieceOfSet k Y y0).mul_mem ((affinePieceOfSet k Y y0).algebraMap_mem c)
      ((affinePieceOfSet k Y y0).pow_mem hr _)⟩
  | add x y _ _ hx hy =>
    obtain ⟨D1, h1⟩ := hx
    obtain ⟨D2, h2⟩ := hy
    exact ⟨max D1 D2, fun h hh => by
      rw [add_mul]
      exact (affinePieceOfSet k Y y0).add_mem (h1 h (le_of_max_le_left hh)) (h2 h (le_of_max_le_right hh))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨D1, h1⟩ := hx
    obtain ⟨D2, h2⟩ := hy
    refine ⟨D1 + D2, fun h hh => ?_⟩
    obtain ⟨e, rfl⟩ : ∃ e, h = D1 + e := ⟨h - D1, by omega⟩
    have : x * y * (y1 / y0) ^ (D1 + e) = (x * (y1 / y0) ^ D1) * (y * (y1 / y0) ^ e) := by
      rw [pow_add]; ring
    rw [this]
    exact (affinePieceOfSet k Y y0).mul_mem (h1 D1 le_rfl) (h2 e (by omega))

theorem exists_isIntegral_mul_pow_ratio {Y : Set F} {y0 y1 : F} (h0 : y0 ≠ 0) (h1 : y1 ≠ 0) (hy1 : y1 ∈ Y)
    {ω : F} (hω : IsIntegral (affinePieceOfSet k Y y1) ω) :
    ∃ D, ∀ h, D ≤ h → IsIntegral (affinePieceOfSet k Y y0) (ω * (y1 / y0) ^ h) := by
  classical
  obtain ⟨p, hpm, hpx, hc⟩ := exists_monic_coeff_mem_of_isIntegral hω
  choose Df hDf using fun i => exists_mul_pow_ratio_mem_affinePieceOfSet h0 h1 hy1 (hc i)
  refine ⟨(Finset.range p.natDegree).sup Df, fun h hh => ?_⟩
  rw [mul_comm]
  refine isIntegral_mul_of_coeff hpm hpx (fun i hi => ?_)
  have hle : Df i ≤ h * (p.natDegree - i) := by
    have h1' : Df i ≤ (Finset.range p.natDegree).sup Df :=
      Finset.le_sup (f := Df) (Finset.mem_range.2 hi)
    have : h ≤ h * (p.natDegree - i) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [← pow_mul, mul_comm]
  exact hDf i _ hle

end Piece

end Foliation.Curves.Local.Uniformization

namespace Foliation.Curves.Local.Uniformization

open Statement.RankOne

section Gens

variable {k F : Type u} [Field k] [CharZero k] [Field F] [Algebra k F]

theorem exists_finset_integralClosure_le_adjoin {Y : Finset F} {y0 : F}
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    (hfrac : ∀ f : F, ∃ d ∈ affinePieceOfSet k (Y : Set F) y0, d ≠ 0 ∧
      IsIntegral (affinePieceOfSet k (Y : Set F) y0) (d * f)) :
    ∃ W0 : Finset F, (∀ w ∈ W0, IsIntegral (affinePieceOfSet k (Y : Set F) y0) w) ∧
      ∀ x, IsIntegral (affinePieceOfSet k (Y : Set F) y0) x →
        x ∈ Algebra.adjoin k ((affinePieceOfSet k (Y : Set F) y0 : Set F) ∪ (W0 : Set F)) := by
  classical
  set A := affinePieceOfSet k (Y : Set F) y0 with hAdef
  obtain ⟨T, hT⟩ := hfg
  choose dF hdA hd0 hdI using hfrac
  let S : Finset F := T.image (fun t => dF t * t)
  let A' : Subalgebra k F := Algebra.adjoin k ((A : Set F) ∪ (S : Set F))
  have hAA' : A ≤ A' := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hSA' : ∀ s ∈ S, s ∈ A' := fun s hs => Algebra.subset_adjoin (Or.inr hs)

  have hA'int : ∀ b ∈ A', IsIntegral A b := by
    intro b hb
    have : A' ≤ (integralClosure A F).restrictScalars k := by
      refine Algebra.adjoin_le ?_
      rintro z (hz | hz)
      · exact isIntegral_algebraMap (x := (⟨z, hz⟩ : A))
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hz
        exact hdI t
    exact this hb

  have hFG : A'.FG := by
    refine ⟨(Y.image (fun z => z / y0)) ∪ S, ?_⟩
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      intro z hz
      rw [Finset.coe_union, Finset.coe_image] at hz
      rcases hz with hz | hz
      · exact hAA' (Algebra.subset_adjoin hz)
      · exact hSA' z hz
    · refine Algebra.adjoin_le ?_
      rintro z (hz | hz)
      · refine (Algebra.adjoin_le ?_ : A ≤ _) hz
        intro w hw
        exact Algebra.subset_adjoin (by rw [Finset.coe_union, Finset.coe_image]; exact Or.inl hw)
      · exact Algebra.subset_adjoin (by rw [Finset.coe_union]; exact Or.inr hz)

  have hQ : Algebra.adjoin k (T : Set F) ≤ locAtUnits A' ⊤ := by
    refine Algebra.adjoin_le ?_
    intro t ht
    refine ⟨dF t * t, hSA' _ (Finset.mem_image.2 ⟨t, ht, rfl⟩), dF t, hAA' (hdA t),
      ⟨hd0 t, Subring.mem_top _, Subring.mem_top _⟩, ?_⟩
    rw [mul_div_cancel_left₀ _ (hd0 t)]
  have hFrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A' := by
    intro x
    have hx : x ∈ IntermediateField.adjoin k (T : Set F) := by rw [hT]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
    by_cases hs0 : s = 0
    · exact ⟨0, A'.zero_mem, 1, A'.one_mem, one_ne_zero, by rw [hs0, div_zero, zero_div]⟩
    obtain ⟨r1, hr1, r2, hr2, hr2V, rfl⟩ := hQ hr
    obtain ⟨s1, hs1, s2, hs2, hs2V, rfl⟩ := hQ hs
    have hs10 : s1 ≠ 0 := by intro h; apply hs0; rw [h, zero_div]
    refine ⟨r1 * s2, A'.mul_mem hr1 hs2, r2 * s1, A'.mul_mem hr2 hs1,
      mul_ne_zero hr2V.1 hs10, ?_⟩
    rw [div_div_div_eq]
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  obtain ⟨-, T', hT'fin, hT'eq⟩ := Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k hFG hFrac

  have hnorm : ∀ z ∈ Desingularization.LogRegularModels.normalization A', IsIntegral A' z := by
    intro z hz
    have : Desingularization.LogRegularModels.normalization A' ≤ (integralClosure A' F).restrictScalars k := by
      refine Algebra.adjoin_le ?_
      intro w hw
      exact hw
    exact this hz
  refine ⟨S ∪ hT'fin.toFinset, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hw
      exact hdI t
    · have hw' : w ∈ (Desingularization.LogRegularModels.normalization A' : Set F) := by
        rw [hT'eq]; exact Submodule.subset_span (hT'fin.mem_toFinset.1 hw)
      exact isIntegral_trans_subalgebra hA'int (hnorm w hw')
  · intro x hx
    have hx' : x ∈ (Desingularization.LogRegularModels.normalization A' : Set F) :=
      Algebra.subset_adjoin (isIntegral_of_le_subalgebra hAA' hx)
    rw [hT'eq] at hx'
    clear hx
    set B := Algebra.adjoin k ((A : Set F) ∪ ((S ∪ hT'fin.toFinset : Finset F) : Set F))
    have hA'B : A' ≤ B := Algebra.adjoin_mono (by
      intro z hz
      rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (by rw [Finset.coe_union]; exact Or.inl hz))
    have hT'B : T' ⊆ B := fun z hz =>
      Algebra.subset_adjoin (Or.inr (by rw [Finset.coe_union]; exact Or.inr (by simpa using hz)))
    induction hx' using Submodule.span_induction with
    | mem z hz => exact hT'B hz
    | zero => exact B.zero_mem
    | add a b _ _ ha hb => exact B.add_mem ha hb
    | smul a z _ hz => exact B.mul_mem (hA'B a.2) hz

end Gens

end Foliation.Curves.Local.Uniformization

namespace Foliation.Curves.Local.Uniformization

open Statement.RankOne

section Construct

attribute [local instance] Classical.propDecidable

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

noncomputable def monomialsOfDegree (Y₀ : Finset F) : ℕ → Finset F
  | 0 => {1}
  | h + 1 => Finset.image₂ (· * ·) Y₀ (monomialsOfDegree Y₀ h)

theorem pow_mem_monomialsOfDegree {Y₀ : Finset F} {y : F} (hy : y ∈ Y₀) (h : ℕ) : y ^ h ∈ monomialsOfDegree Y₀ h := by
  induction h with
  | zero => simp [monomialsOfDegree]
  | succ h ih => rw [pow_succ']; exact Finset.mem_image₂.2 ⟨y, hy, y ^ h, ih, rfl⟩

theorem mul_pow_mem_monomialsOfDegree {Y₀ : Finset F} {y z : F} (hy : y ∈ Y₀) (hz : z ∈ Y₀) (h : ℕ) :
    z * y ^ h ∈ monomialsOfDegree Y₀ (h + 1) :=
  Finset.mem_image₂.2 ⟨z, hz, y ^ h, pow_mem_monomialsOfDegree hy h, rfl⟩

theorem div_pow_mem_affinePieceOfSet_of_mem_monomialsOfDegree {Y₀ : Finset F} {y0 : F} (h0 : y0 ≠ 0) :
    ∀ (h : ℕ) (z : F), z ∈ monomialsOfDegree Y₀ h → z / y0 ^ h ∈ affinePieceOfSet k (Y₀ : Set F) y0 := by
  intro h
  induction h with
  | zero =>
    intro z hz
    simp only [monomialsOfDegree, Finset.mem_singleton] at hz
    subst hz
    simp [(affinePieceOfSet k (Y₀ : Set F) y0).one_mem]
  | succ h ih =>
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.1 hz
    have : a * b / y0 ^ (h + 1) = (a / y0) * (b / y0 ^ h) := by
      rw [pow_succ']; field_simp
    rw [this]
    exact (affinePieceOfSet k (Y₀ : Set F) y0).mul_mem (div_mem_affinePieceOfSet (Finset.mem_coe.2 ha)) (ih b hb)

theorem map_mem_monomialsOfDegree {Y₀ : Finset F} (σ : F ≃ₐ[k] F) (hσ : ∀ y ∈ Y₀, σ y ∈ Y₀) :
    ∀ (h : ℕ) (z : F), z ∈ monomialsOfDegree Y₀ h → σ z ∈ monomialsOfDegree Y₀ h := by
  intro h
  induction h with
  | zero => intro z hz; simp only [monomialsOfDegree, Finset.mem_singleton] at hz ⊢; rw [hz, map_one]
  | succ h ih =>
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_image₂.1 hz
    rw [map_mul]
    exact Finset.mem_image₂.2 ⟨σ a, hσ a ha, σ b, ih b hb, rfl⟩

theorem map_mem_affinePieceOfSet {Y₀ : Set F} (σ : F ≃ₐ[k] F) (hσ : ∀ y ∈ Y₀, σ y ∈ Y₀) {y a : F}
    (ha : a ∈ affinePieceOfSet k Y₀ y) : σ a ∈ affinePieceOfSet k Y₀ (σ y) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    rw [map_div₀]; exact div_mem_affinePieceOfSet (hσ z hz)
  | algebraMap c => rw [AlgEquiv.commutes]; exact (affinePieceOfSet k Y₀ (σ y)).algebraMap_mem c
  | add x z _ _ hx hz => rw [map_add]; exact (affinePieceOfSet k Y₀ (σ y)).add_mem hx hz
  | mul x z _ _ hx hz => rw [map_mul]; exact (affinePieceOfSet k Y₀ (σ y)).mul_mem hx hz

theorem isIntegral_map_affinePieceOfSet {Y₀ : Set F} (σ : F ≃ₐ[k] F) (hσ : ∀ y ∈ Y₀, σ y ∈ Y₀) {y ω : F}
    (hω : IsIntegral (affinePieceOfSet k Y₀ y) ω) : IsIntegral (affinePieceOfSet k Y₀ (σ y)) (σ ω) := by
  obtain ⟨p, hpm, hpx, hc⟩ := exists_monic_coeff_mem_of_isIntegral hω
  refine isIntegral_of_coeff_mem (p := p.map (σ : F →+* F)) (hpm.map _) ?_ (fun i => ?_)
  · have hev : p.eval ω = 0 := by rw [← Polynomial.coe_aeval_eq_eval]; exact hpx
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.eval_map]
    have e : σ ω = (σ : F →+* F) ω := rfl
    rw [e, Polynomial.eval₂_at_apply, hev, map_zero]
  · rw [Polynomial.coeff_map]
    exact map_mem_affinePieceOfSet σ hσ (hc i)

variable [CharZero k]

theorem exists_galoisStable_normalisation (Y₀ : Finset F) (Γ : Finset (F ≃ₐ[k] F)) (h1 : 1 ∈ Γ)
    (hmul : ∀ σ ∈ Γ, ∀ τ ∈ Γ, σ * τ ∈ Γ) (hstab : ∀ σ ∈ Γ, ∀ y ∈ Y₀, σ y ∈ Y₀)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    (hfrac : ∀ y0 ∈ Y₀, y0 ≠ 0 → ∀ f : F, ∃ d ∈ affinePieceOfSet k (Y₀ : Set F) y0, d ≠ 0 ∧
      IsIntegral (affinePieceOfSet k (Y₀ : Set F) y0) (d * f)) :
    ∃ (Y : Finset F) (h : ℕ), (∀ σ ∈ Γ, ∀ y ∈ Y, σ y ∈ Y) ∧
      (∀ y0 ∈ Y₀, y0 ≠ 0 → y0 ^ h ∈ Y) ∧
      ∀ y0 ∈ Y₀, y0 ≠ 0 → ∀ z, z ∈ affinePieceOfSet k (Y : Set F) (y0 ^ h) ↔
        IsIntegral (affinePieceOfSet k (Y₀ : Set F) y0) z := by

  have hg : ∀ y0 ∈ Y₀, y0 ≠ 0 → ∃ W0 : Finset F,
      (∀ w ∈ W0, IsIntegral (affinePieceOfSet k (Y₀ : Set F) y0) w) ∧
      ∀ x, IsIntegral (affinePieceOfSet k (Y₀ : Set F) y0) x →
        x ∈ Algebra.adjoin k ((affinePieceOfSet k (Y₀ : Set F) y0 : Set F) ∪ (W0 : Set F)) :=
    fun y0 hy0 h0 => exists_finset_integralClosure_le_adjoin hfg (hfrac y0 hy0 h0)
  choose! Wf hWf1 hWf2 using hg
  let W0 : Finset F := (Y₀.filter (· ≠ 0)).biUnion Wf
  let W : Finset F := Γ.biUnion (fun σ => W0.image σ)
  have hW0W : ∀ w ∈ W0, w ∈ W := fun w hw =>
    Finset.mem_biUnion.2 ⟨1, h1, Finset.mem_image.2 ⟨w, hw, rfl⟩⟩
  have hWσ : ∀ σ ∈ Γ, ∀ w ∈ W, σ w ∈ W := by
    intro σ hσ w hw
    obtain ⟨τ, hτ, hw'⟩ := Finset.mem_biUnion.1 hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw'
    exact Finset.mem_biUnion.2 ⟨σ * τ, hmul σ hσ τ hτ, Finset.mem_image.2 ⟨v, hv, rfl⟩⟩

  have hD : ∀ t : F × F × F, ∃ D : ℕ, ∀ h, D ≤ h → t.2.1 ∈ Y₀ → t.2.2 ∈ Y₀ → t.2.1 ≠ 0 →
      t.2.2 ≠ 0 → IsIntegral (affinePieceOfSet k (Y₀ : Set F) t.2.2) t.1 →
      IsIntegral (affinePieceOfSet k (Y₀ : Set F) t.2.1) (t.1 * (t.2.2 / t.2.1) ^ h) := by
    rintro ⟨ω, y0, y1⟩
    by_cases hc : y1 ∈ Y₀ ∧ y0 ≠ 0 ∧ y1 ≠ 0 ∧ IsIntegral (affinePieceOfSet k (Y₀ : Set F) y1) ω
    · obtain ⟨D, hD⟩ := exists_isIntegral_mul_pow_ratio hc.2.1 hc.2.2.1 (Finset.mem_coe.2 hc.1) hc.2.2.2
      exact ⟨D, fun h hh _ _ _ _ _ => hD h hh⟩
    · exact ⟨0, fun h _ _ hy1 hy0 hy1' hω => absurd ⟨hy1, hy0, hy1', hω⟩ hc⟩
  choose Df hDf using hD
  let h : ℕ := max 1 ((W ×ˢ Y₀ ×ˢ Y₀).sup Df)
  have hh1 : 1 ≤ h := le_max_left _ _
  have hhD : ∀ ω ∈ W, ∀ y0 ∈ Y₀, ∀ y1 ∈ Y₀, Df (ω, y0, y1) ≤ h := fun ω hω y0 hy0 y1 hy1 =>
    le_trans (Finset.le_sup (f := Df) (Finset.mem_product.2 ⟨hω, Finset.mem_product.2 ⟨hy0, hy1⟩⟩))
      (le_max_right _ _)

  let Ext : Finset F := ((W ×ˢ Y₀).filter (fun p => p.2 ≠ 0 ∧
    IsIntegral (affinePieceOfSet k (Y₀ : Set F) p.2) p.1)).image (fun p => p.1 * p.2 ^ h)
  let Y : Finset F := monomialsOfDegree Y₀ h ∪ Ext
  have memExt : ∀ x, x ∈ Ext ↔ ∃ ω ∈ W, ∃ y1 ∈ Y₀, y1 ≠ 0 ∧
      IsIntegral (affinePieceOfSet k (Y₀ : Set F) y1) ω ∧ x = ω * y1 ^ h := by
    intro x
    simp only [Ext, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨ω, y1, ⟨⟨hω, hy1⟩, h0, hI⟩, rfl⟩; exact ⟨ω, hω, y1, hy1, h0, hI, rfl⟩
    · rintro ⟨ω, hω, y1, hy1, h0, hI, rfl⟩; exact ⟨ω, y1, ⟨⟨hω, hy1⟩, h0, hI⟩, rfl⟩
  refine ⟨Y, h, ?_, ?_, ?_⟩
  ·
    intro σ hσ y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact Finset.mem_union_left _ (map_mem_monomialsOfDegree σ (hstab σ hσ) h y hy)
    · obtain ⟨ω, hω, y1, hy1, h0, hI, rfl⟩ := (memExt y).1 hy
      refine Finset.mem_union_right _ ((memExt _).2 ⟨σ ω, hWσ σ hσ ω hω, σ y1, hstab σ hσ y1 hy1,
        (map_ne_zero σ).2 h0, ?_, by rw [map_mul, map_pow]⟩)
      exact isIntegral_map_affinePieceOfSet σ (fun y hy => hstab σ hσ y (Finset.mem_coe.1 hy)) hI
  · intro y0 hy0 _
    exact Finset.mem_union_left _ (pow_mem_monomialsOfDegree hy0 h)
  · intro y0 hy0 h0 z
    constructor
    · intro hz
      have : affinePieceOfSet k (Y : Set F) (y0 ^ h) ≤
          (integralClosure (affinePieceOfSet k (Y₀ : Set F) y0) F).restrictScalars k := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨w, hw, rfl⟩
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hw) with hw | hw
        · exact isIntegral_algebraMap (x := (⟨_, div_pow_mem_affinePieceOfSet_of_mem_monomialsOfDegree h0 h w hw⟩ :
            affinePieceOfSet k (Y₀ : Set F) y0))
        · obtain ⟨ω, hω, y1, hy1, h1', hI, rfl⟩ := (memExt w).1 hw
          have := hDf (ω, y0, y1) h (hhD ω hω y0 hy0 y1 hy1) hy0 hy1 h0 h1' hI
          have e : ω * y1 ^ h / y0 ^ h = ω * (y1 / y0) ^ h := by rw [div_pow, mul_div_assoc]
          dsimp only; rw [e]; exact this
      exact this hz
    · intro hz
      refine (Algebra.adjoin_le ?_ : Algebra.adjoin k ((affinePieceOfSet k (Y₀ : Set F) y0 : Set F) ∪
        (Wf y0 : Set F)) ≤ affinePieceOfSet k (Y : Set F) (y0 ^ h)) (hWf2 y0 hy0 h0 z hz)
      rintro x (hx | hx)
      · refine (Algebra.adjoin_le ?_ : affinePieceOfSet k (Y₀ : Set F) y0 ≤ _) hx
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨e, he⟩ : ∃ e, h = e + 1 := ⟨h - 1, by omega⟩
        have hm : u * y0 ^ e ∈ Y := Finset.mem_union_left _ (by
          rw [he]; exact mul_pow_mem_monomialsOfDegree hy0 (Finset.mem_coe.1 hu) e)
        have : u / y0 = u * y0 ^ e / y0 ^ h := by rw [he, pow_succ]; field_simp
        dsimp only; rw [this]; exact div_mem_affinePieceOfSet (Finset.mem_coe.2 hm)
      · have hxW : x ∈ W := hW0W x (Finset.mem_biUnion.2 ⟨y0, Finset.mem_filter.2 ⟨hy0, h0⟩, hx⟩)
        have hm : x * y0 ^ h ∈ Y := Finset.mem_union_right _ ((memExt _).2
          ⟨x, hxW, y0, hy0, h0, hWf1 y0 hy0 h0 x hx, rfl⟩)
        have : x = x * y0 ^ h / y0 ^ h := by rw [mul_div_cancel_right₀ _ (pow_ne_zero _ h0)]
        rw [this]; exact div_mem_affinePieceOfSet (Finset.mem_coe.2 hm)

end Construct

end Foliation.Curves.Local.Uniformization
