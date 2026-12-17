import LargeCharacteristic.LocalInvariant.Multiplicity
import LargeCharacteristic.LocalInvariant.Admissible
import LargeCharacteristic.LocalInvariant.GaugeCentre
import LargeCharacteristic.LocalInvariant.Primary
import LargeCharacteristic.Invariant.CompletionComparison

noncomputable section

namespace LargeCharacteristic

open IsLocalRing
open scoped ENNReal

universe u

variable {D : Type u} [CommRing D] [IsLocalRing D] {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField D) p] {N : ℕ} [NeZero N]

private theorem independence_span_sub_sup_map_eq {V : Type*} [CommRing V] {ι : Type*}
    (φ : V →+* D) (x : ι → D) {c c' : ι → V} {I : Ideal V} (h : ∀ i, c i - c' i ∈ I) :
    Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ I.map φ =
      Ideal.span (Set.range fun i => x i - φ (c' i)) ⊔ I.map φ := by
  have key : ∀ c c' : ι → V, (∀ i, c i - c' i ∈ I) →
      Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ I.map φ ≤
        Ideal.span (Set.range fun i => x i - φ (c' i)) ⊔ I.map φ := by
    intro c c' h
    refine sup_le ?_ le_sup_right
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : x i - φ (c' i) ∈ Ideal.span (Set.range fun i => x i - φ (c' i)) ⊔ I.map φ :=
      Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
    have h2 : φ (c i - c' i) ∈ Ideal.span (Set.range fun i => x i - φ (c' i)) ⊔ I.map φ :=
      Ideal.mem_sup_right (Ideal.mem_map_of_mem φ (h i))
    have h3 : x i - φ (c i) = (x i - φ (c' i)) - φ (c i - c' i) := by
      rw [map_sub]
      ring
    show x i - φ (c i) ∈ _
    rw [h3]
    exact Ideal.sub_mem _ h1 h2
  refine le_antisymm (key c c' h) (key c' c fun i => ?_)
  rw [← neg_sub]
  exact I.neg_mem (h i)

set_option maxHeartbeats 1000000 in
theorem ClassDD.inv_eq_inv (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) {ι : Type*}
    [Fintype ι] {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f) :
    ClassDD.inv D g = f.inv g := by
  refine le_antisymm ?_ ?_
  · unfold MonicSystem.inv
    refine le_iInf₂ fun c C => le_iInf fun h => ?_
    obtain ⟨F, e, hw, -⟩ :=
      LocalInvariant.exists_weightedProjection_of_admissible hφ.isProjection hx hf h
    have hCw : C.w = F.w ∘ e := funext fun s => (hw s).symm
    refine (iInf_le (fun F : WeightedProjection D => ENNReal.ofReal (g.psi F.w)) F).trans
      (le_of_eq ?_)
    rw [hCw, LocalInvariant.psi_comp_equiv]
  · unfold ClassDD.inv
    refine le_iInf fun F => ?_
    have hcard : Fintype.card (Fin F.n) ≤ N :=
      (LocalInvariant.card_lt_of_isProjection hD F.isProjection hdim).le
    have hle : F.system.inv g ≤ ENNReal.ofReal (g.psi F.w) := F.system.inv_le g F.admissible
    have hne : F.system.inv g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    obtain ⟨c', C', hopt⟩ := MonicSystem.exists_isOptimal F.system g hg hcard hne
    obtain ⟨F', e', hw', -⟩ := LocalInvariant.exists_weightedProjection_of_admissible
      F.isProjection F.surjective_eval F.isCharacteristicSystem hopt.1
    have hrat : ∀ s, ∃ q : ℚ, F'.w s = q := fun s => by
      obtain ⟨q, hq⟩ := MonicSystem.IsOptimal.weights_rational F.system g hcard hopt (e'.symm s)
      exact ⟨q, by rw [← hq, ← hw', e'.apply_symm_apply]⟩
    obtain ⟨c₂, C₂, had₂, ⟨e₂, hw₂⟩, -⟩ :=
      LocalInvariant.exists_admissible_of_weightedProjection hD F' hrat hφ hx hf
    have h1 : g.psi C₂.w = g.psi F'.w := by
      have : F'.w = C₂.w ∘ e₂ := funext fun s => (hw₂ s).symm
      rw [this, LocalInvariant.psi_comp_equiv]
    have h2 : g.psi C'.w = g.psi F'.w := by
      have : C'.w = F'.w ∘ e' := funext fun s => (hw' s).symm
      rw [this, LocalInvariant.psi_comp_equiv]
    calc f.inv g ≤ ENNReal.ofReal (g.psi C₂.w) := f.inv_le g had₂
      _ = ENNReal.ofReal (g.psi C'.w) := by rw [h1, h2]
      _ = F.system.inv g := hopt.2
      _ ≤ ENNReal.ofReal (g.psi F.w) := hle

theorem ClassDD.dIdeal_eq (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) {ι : Type*}
    [Fintype ι] {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f)
    {c : ι → MvPowerSeries σ (ResidueField D)} {C : Centre σ (ResidueField D)}
    (hJ : f.IsOptimal g c C) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ClassDD.dIdeal D g a = Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ (C.ideal a).map φ := by
  have hinv := ClassDD.inv_eq_inv hD g hg hdim hφ hx hf
  have hcardσ : Fintype.card σ ≤ N :=
    (LocalInvariant.card_lt_of_isProjection hD hφ.isProjection hdim).le
  have hall : ∀ F : WeightedProjection D, ENNReal.ofReal (g.psi F.w) = ClassDD.inv D g →
      F.ideal a = Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ (C.ideal a).map φ := by
    intro F hF
    have hred : IsReductionProjection D F.φ :=
      LocalInvariant.isReductionProjection_of_admissible hD F.isProjection F.surjective_eval
        F.isCharacteristicSystem F.admissible
    have hcard : Fintype.card (Fin F.n) ≤ N :=
      (LocalInvariant.card_lt_of_isProjection hD F.isProjection hdim).le
    have hoptF : F.system.IsOptimal g 0 F.centre := ⟨F.admissible, by
      rw [← ClassDD.inv_eq_inv hD g hg hdim hred F.surjective_eval F.isCharacteristicSystem]
      exact hF⟩
    have hrat : ∀ s, ∃ q : ℚ, F.w s = q :=
      MonicSystem.IsOptimal.weights_rational F.system g hcard hoptF
    obtain ⟨c₂, C₂, had₂, ⟨e₂, hw₂⟩, hI₂⟩ :=
      LocalInvariant.exists_admissible_of_weightedProjection hD F hrat hφ hx hf
    have hpsi : g.psi C₂.w = g.psi F.w := by
      have : F.w = C₂.w ∘ e₂ := funext fun s => (hw₂ s).symm
      rw [this, LocalInvariant.psi_comp_equiv]
    have hopt₂ : f.IsOptimal g c₂ C₂ := ⟨had₂, by rw [hpsi, hF, hinv]⟩
    obtain ⟨hCeq, hc⟩ := MonicSystem.IsOptimal.pairEquiv f g hg hcardσ hJ hopt₂
    rw [← hI₂ a ha ha1, hCeq a]
    refine independence_span_sub_sup_map_eq φ x fun i => ?_
    have h1 : c i - c₂ i ∈ C.ideal a := C.ideal_antitone ha1 (hc i)
    rw [← hCeq a, ← neg_sub]
    exact (C.ideal a).neg_mem h1
  obtain ⟨F₀, e₀, hw₀, hx₀, hI₀, -⟩ :=
    LocalInvariant.exists_weightedProjection_of_admissible hφ.isProjection hx hf hJ.1
  have hF₀ : ENNReal.ofReal (g.psi F₀.w) = ClassDD.inv D g := by
    have : C.w = F₀.w ∘ e₀ := funext fun s => (hw₀ s).symm
    rw [hinv, ← hJ.2, this, LocalInvariant.psi_comp_equiv]
  unfold ClassDD.dIdeal
  exact le_antisymm ((iInf₂_le F₀ hF₀).trans (hall F₀ hF₀).le)
    (le_iInf₂ fun F hF => (hall F hF).ge)

theorem ClassDD.dIdeal_eq_of_admissible (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) {ι : Type*}
    [Fintype ι] {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f)
    {c : ι → MvPowerSeries σ (ResidueField D)} {C : Centre σ (ResidueField D)}
    (h : f.Admissible c C) (hle : ENNReal.ofReal (g.psi C.w) ≤ ClassDD.inv D g) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ClassDD.dIdeal D g a = Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ (C.ideal a).map φ :=
  ClassDD.dIdeal_eq hD g hg hdim hφ hx hf
    ⟨h, le_antisymm (hle.trans (ClassDD.inv_eq_inv hD g hg hdim hφ hx hf).le) (f.inv_le g h)⟩
    ha ha1

theorem ClassDD.exists_optimal (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) :
    ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField D) →+* D) (m : ℕ) (x : Fin m → D)
      (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField D)) (Fin m))
      (c : Fin m → MvPowerSeries (Fin n) (ResidueField D)) (C : Centre (Fin n) (ResidueField D)),
      IsReductionProjection D φ ∧ Function.Surjective (MvPolynomial.eval₂Hom φ x) ∧
        IsCharacteristicSystem D φ x f ∧ f.IsOptimal g c C := by
  obtain ⟨n, φ, hφ, -⟩ := ClassDD.exists_isReductionProjection hD
  obtain ⟨m, x, hx⟩ := LocalInvariant.exists_surjective_eval₂Hom hφ.isProjection
  obtain ⟨f, hf⟩ := LocalInvariant.exists_isCharacteristicSystem hφ.isProjection x
  obtain ⟨c₁, hc₁⟩ := LocalInvariant.exists_admissible_one hD hφ hx hf
  have hcard : Fintype.card (Fin n) ≤ N :=
    (LocalInvariant.card_lt_of_isProjection hD hφ.isProjection hdim).le
  have hne : f.inv g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (f.inv_le g hc₁)
  obtain ⟨c, C, hJ⟩ := MonicSystem.exists_isOptimal f g hg hcard hne
  exact ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩

theorem ClassDD.inv_ne_top (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) : ClassDD.inv D g ≠ ⊤ := by
  obtain ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩ := ClassDD.exists_optimal hD g hg hdim
  rw [ClassDD.inv_eq_inv hD g hg hdim hφ hx hf]
  exact MonicSystem.IsOptimal.inv_ne_top f hJ

theorem ClassDD.pStar_eq (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) {ι : Type*}
    [Fintype ι] {x : ι → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries σ (ResidueField D)) ι} (hf : IsCharacteristicSystem D φ x f)
    {c : ι → MvPowerSeries σ (ResidueField D)} {C : Centre σ (ResidueField D)}
    (hJ : f.IsOptimal g c C) :
    ClassDD.pStar D g = Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ C.plusIdeal.map φ := by
  obtain ⟨F₀, e₀, hw₀, hx₀, hI₀, hP₀⟩ :=
    LocalInvariant.exists_weightedProjection_of_admissible hφ.isProjection hx hf hJ.1
  have h1 : ClassDD.dIdeal D g 1 = F₀.ideal 1 := by
    rw [ClassDD.dIdeal_eq hD g hg hdim hφ hx hf hJ one_pos le_rfl, WeightedProjection.ideal, hx₀,
      hI₀]
  rw [ClassDD.pStar, h1, (LocalInvariant.weightedProjection_radical_ideal_one hD F₀).2, hx₀, hP₀]

theorem ClassDD.pStar_isPrime (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) : (ClassDD.pStar D g).IsPrime := by
  obtain ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩ := ClassDD.exists_optimal hD g hg hdim
  obtain ⟨F₀, e₀, hw₀, hx₀, hI₀, hP₀⟩ :=
    LocalInvariant.exists_weightedProjection_of_admissible hφ.isProjection hx hf hJ.1
  rw [ClassDD.pStar_eq hD g hg hdim hφ hx hf hJ, ← hx₀, ← hP₀]
  exact (LocalInvariant.weightedProjection_radical_ideal_one hD F₀).1

theorem ClassDD.dIdeal_isPrimary (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (ClassDD.dIdeal D g a).IsPrimary ∧ (ClassDD.dIdeal D g a).radical = ClassDD.pStar D g := by
  obtain ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩ := ClassDD.exists_optimal hD g hg hdim
  obtain ⟨F₀, e₀, hw₀, hx₀, hI₀, hP₀⟩ :=
    LocalInvariant.exists_weightedProjection_of_admissible hφ.isProjection hx hf hJ.1
  have h1 : ClassDD.dIdeal D g a = F₀.ideal a := by
    rw [ClassDD.dIdeal_eq hD g hg hdim hφ hx hf hJ ha ha1, WeightedProjection.ideal, hx₀, hI₀]
  obtain ⟨hprim, hrad⟩ := LocalInvariant.weightedProjection_ideal_isPrimary hD F₀ ha ha1
  rw [h1, ClassDD.pStar_eq hD g hg hdim hφ hx hf hJ, ← hx₀, ← hP₀]
  exact ⟨hprim, hrad⟩

end LargeCharacteristic

end
