import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.IsometricAlgEquivExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.RationalRankResidueTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace JacobianBound

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem algebraicIndependent_of_isGaussTuple {R : Type*} [CommRing R] [Algebra R Ω] (L : IntermediateField k Ω)
    (hR : ∀ z : R, algebraMap R Ω z ∈ L) (hinj : Function.Injective (algebraMap R Ω)) {n : ℕ}
    {x : Fin n → Ω} {r : Fin n → ℝ≥0} (h : IsGaussTuple (normValuation Ω) L.val x r) (hr : ∀ i, 0 < r i) :
    AlgebraicIndependent R x := by
  rw [algebraicIndependent_iff]
  intro p hp
  let φ : R →+* L := (algebraMap R Ω).codRestrict L.toSubring hR
  have hev : MvPolynomial.eval₂ (L.val : L →+* Ω) x (p.map φ) = 0 := by
    rw [MvPolynomial.eval₂_map]
    exact hp
  ext d
  have h1 := h.2 (p.map φ) d
  rw [hev, map_zero] at h1
  have hpos : 0 < ∏ i, r i ^ d i := Finset.prod_pos fun i _ => pow_pos (hr i) _
  have h2 : normValuation Ω (L.val ((p.map φ).coeff d)) = 0 :=
    le_antisymm (by
      by_contra hc
      exact absurd h1 (not_le.2 (mul_pos (not_le.1 hc) hpos))) bot_le
  rw [Valuation.zero_iff, MvPolynomial.coeff_map] at h2
  have h3 : algebraMap R Ω (p.coeff d) = 0 := h2
  rw [MvPolynomial.coeff_zero_apply]
  exact hinj (by rw [h3, map_zero])

open Classical in
theorem coe_image_univ {n : ℕ} (f : Fin n → Ω) : ((Finset.univ.image f : Finset Ω) : Set Ω) = Set.range f := by
  simp

open Classical in
theorem trdeg_adjoinParams_le (L : IntermediateField k Ω) {n : ℕ} (f : Fin n → Ω) :
    Algebra.trdeg k (adjoinParams L f) ≤ Algebra.trdeg k L + n := by
  have h := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedPoint.trdeg_sup_adjoin_le L (Finset.univ.image f)
  rw [coe_image_univ] at h
  refine h.trans (add_le_add le_rfl ?_)
  have := (Finset.card_image_le (s := Finset.univ) (f := f))
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

theorem le_trdeg_adjoinParams_adjoinParams (K L L₀ : IntermediateField k Ω) (hKL : K ≤ L) {q : ℕ} (z : Fin (1 + q) → Ω)
    (rz : Fin (1 + q) → ℝ≥0) (hz : IsGaussTuple (normValuation Ω) L.val z rz) (hrz : ∀ i, 0 < rz i) (u : Ω)
    (hu : z (Fin.castAdd q 0) = u) (hL₀ : adjoinParams K ![u] ≤ L₀) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0)
    (hb : IsGaussTuple (normValuation Ω) L₀.val b r) (hr : ∀ i, 0 < r i) (n₀ : ℕ) (hK : Algebra.trdeg k K = n₀) :
    ((n₀ + (m + 1) : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg k (adjoinParams (adjoinParams K ![u]) b) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  have hcard := hs.cardinalMk_eq_trdeg
  rw [hK] at hcard
  have hsfin : Finite s := Cardinal.lt_aleph0_iff_finite.1 (by rw [hcard]; exact Cardinal.natCast_lt_aleph0)
  have : Fintype s := Fintype.ofFinite s
  have hcs : Fintype.card s = n₀ := by
    rw [Cardinal.mk_fintype] at hcard; exact_mod_cast hcard
  let eq : Fin n₀ ≃ s := (Fintype.equivFinOfCardEq hcs).symm
  let ι := Fin n₀
  have hcι : Fintype.card ι = n₀ := Fintype.card_fin n₀
  let T : ι → K := fun i => (eq i : K)
  have hTi : AlgebraicIndependent k T := hs.1.comp eq eq.injective
  set T' : ι → Ω := fun i => ((T i : K) : Ω) with hT'def
  have hT' : AlgebraicIndependent k T' := hTi.map' (f := K.val) Subtype.val_injective
  set S := Algebra.adjoin k (Set.range T') with hSdef
  have hSK : ∀ x ∈ S, x ∈ K := by
    intro x hx
    have : S ≤ K.toSubalgebra := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (T i).2)
    exact this hx
  have hKL₀ : K ≤ L₀ := le_trans le_sup_left hL₀
  have huL₀ : u ∈ L₀ := hL₀ (le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩))
  have hzS : AlgebraicIndependent S z :=
    algebraicIndependent_of_isGaussTuple L (fun x => hKL (hSK _ x.2)) Subtype.val_injective hz hrz
  have huS : AlgebraicIndependent S ![u] := by
    have := hzS.comp (fun _ : Fin 1 => Fin.castAdd q 0) (fun a b _ => Subsingleton.elim a b)
    convert this using 1
    funext i
    fin_cases i
    simp [hu]
  set S' := Algebra.adjoin S (Set.range ![u]) with hS'def
  have hS'L₀ : ∀ x ∈ S', x ∈ L₀ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      simpa using huL₀
    | algebraMap s => exact hKL₀ (hSK _ s.2)
    | add x y _ _ hx hy => exact L₀.add_mem hx hy
    | mul x y _ _ hx hy => exact L₀.mul_mem hx hy
  have hbS' : AlgebraicIndependent S' b :=
    algebraicIndependent_of_isGaussTuple L₀ (fun x => hS'L₀ _ x.2) Subtype.val_injective hb hr
  have hy : AlgebraicIndependent S (Sum.elim b ![u]) :=
    AlgebraicIndependent.sumElim_iff.2 ⟨huS, hbS'⟩
  have hall : AlgebraicIndependent k (Sum.elim (Sum.elim b ![u]) T') :=
    AlgebraicIndependent.sumElim_iff.2 ⟨hT', hy⟩
  have hmem : ∀ i, Sum.elim (Sum.elim b ![u]) T' i ∈ adjoinParams (adjoinParams K ![u]) b := by
    rintro ((i | i) | i)
    · exact le_sup_right (a := adjoinParams K ![u]) (subset_adjoin k _ ⟨i, rfl⟩)
    · fin_cases i
      exact le_sup_left (b := adjoin k (Set.range b)) (le_sup_right (a := K) (subset_adjoin k _ ⟨0, rfl⟩))
    · exact le_sup_left (b := adjoin k (Set.range b)) (le_sup_left (b := adjoin k (Set.range ![u])) (T i).2)
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RankTranscendenceBounds.card_le_trdeg_of_algebraicIndependent hmem hall
  simp only [Fintype.card_sum, Fintype.card_fin, hcι] at h
  convert h using 2
  omega

theorem trdeg_fieldRange {E : IntermediateField k Ω} (Q : E →ₐ[k] Ω) :
    Algebra.trdeg k Q.fieldRange = Algebra.trdeg k E := by
  let g : E →ₐ[k] Q.fieldRange :=
    { toFun := fun x => ⟨Q x, x, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp
      commutes' := fun c => by ext; simp }
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => Q.toRingHom.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  exact (AlgEquiv.ofBijective g hg).trdeg_eq.symm

section
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

theorem card_frame_eq_card_coordinateIndex (X : ChartTower p K a FF ℓA) (Y : PushedEmbedding X) {m : ℕ} (b : Fin m → Ω) (r : Fin m → ℝ≥0)
    (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hb : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (Qb : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω) (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange) :
    Fintype.card (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) = Fintype.card R₁.CoordinateIndex := by
  set n₀ := X.C₁.r + X.C₁.c + X.C₁.s with hn₀
  have hK : Algebra.trdeg k K = n₀ := X.C₁.dim_eq.symm
  have hL₀ : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine le_trans ?_ le_sup_left
    refine sup_le (le_trans le_sup_left le_sup_left) ?_
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    refine le_sup_right (a := adjoinParams K a) (subset_adjoin k _ ⟨Fin.castAdd _ 0, ?_⟩)
    simp
  have hrz : ∀ i, 0 < (Fin.append ![Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0)) i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; fin_cases j; simpa using Y.ru_pos
    · rw [Fin.append_right]; simp
  have hlow := le_trdeg_adjoinParams_adjoinParams K (adjoinParams K a) _ le_sup_left _ _ Y.gauss hrz Y.u (by simp) hL₀ b r hb
    (fun i => (hr i).1) n₀ hK
  have hup : Algebra.trdeg k (adjoinParams (adjoinParams K ![Y.u]) b) ≤ ((n₀ + (m + 1) : ℕ) : Cardinal.{u}) := by
    refine (trdeg_adjoinParams_le _ b).trans ?_
    have h1 := trdeg_adjoinParams_le K ![Y.u]
    rw [hK] at h1
    calc Algebra.trdeg k (adjoinParams K ![Y.u]) + m ≤ ((n₀ : Cardinal.{u}) + (1 : ℕ)) + m := add_le_add h1 le_rfl
      _ = ((n₀ + (m + 1) : ℕ) : Cardinal.{u}) := by push_cast; ring
  have hE := le_antisymm hup hlow
  have hF := R₁.dim_eq
  rw [trdeg_fieldRange, hE] at hF
  simp only [Fintype.card_sum, Fintype.card_fin, ValuationChart.CoordinateIndex]
  have := Nat.cast_injective (R := Cardinal.{u}) hF
  omega
end

end JacobianBound
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
