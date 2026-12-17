import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveLatticeBasis
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness

namespace CongruenceModIdeal
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
def congModIdeal (R R' : Subalgebra k Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (hR : R ≤ R') :
    Subalgebra k Ω where
  carrier := {g | g ∈ R' ∧ ∃ g₀ ∈ R, MemIdealSpan R' z (g - g₀)}
  mul_mem' := by
    rintro a b ⟨ha, a₀, ha₀, hA⟩ ⟨hb, b₀, hb₀, hB⟩
    refine ⟨mul_mem ha hb, a₀ * b₀, mul_mem ha₀ hb₀, ?_⟩
    have : a * b - a₀ * b₀ = a * (b - b₀) + b₀ * (a - a₀) := by ring
    rw [this]; exact (hB.mul_left ha).add (hA.mul_left (hR hb₀))
  add_mem' := by
    rintro a b ⟨ha, a₀, ha₀, hA⟩ ⟨hb, b₀, hb₀, hB⟩
    refine ⟨add_mem ha hb, a₀ + b₀, add_mem ha₀ hb₀, ?_⟩
    have : a + b - (a₀ + b₀) = (a - a₀) + (b - b₀) := by ring
    rw [this]; exact hA.add hB
  algebraMap_mem' c := ⟨R'.algebraMap_mem c, algebraMap k Ω c, R.algebraMap_mem c, by
    rw [sub_self]; exact MemIdealSpan.zero⟩

end CongruenceModIdeal

theorem isCenterOfFiniteType_iff {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}
    (C : ValuationChart w K) (κ : Subfield Ω) : C.IsCenterOfFiniteType κ ↔ ∃ B, IsAffineModel κ w K B ∧ C.R = centerSubalgebra w B :=
  ⟨fun ⟨B, hB, h⟩ => ⟨B, hB, SetLike.coe_injective h⟩, fun ⟨B, hB, h⟩ => ⟨B, hB, by rw [h]; rfl⟩⟩

theorem hasPDegree_sum_numCoords {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] {K : IntermediateField k Ω} (C : ValuationChart w K) : HasPDegree K (C.r + C.c + C.s) := by
  obtain rfl : ringExpChar Ω = p := ringExpChar.eq Ω p
  have := PBasisComponents.hasPDegreeOfUniqueComponents (ringExpChar Ω) k Ω K C.coords (fun j => C.mem_of_mem_centerRing (C.coords_mem j)) C.pb
  simpa [HasPDegree, ValuationChart.CoordinateIndex, add_assoc] using this

theorem existsChartExtSameResidue_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsChartExtSameResidue k Ω w := by
  have hw := valuation_algebraMap_eq_one_of_ne_zero (w := w) hk p
  obtain rfl : ringExpChar Ω = p := ringExpChar.eq Ω p
  intro l K' C s r' c' x' y' R' hK hR' hs hx hy hz hxy hvi hr hint hdim
  subst hK
  set z : Fin r' ⊕ Fin c' → Ω := Sum.elim x' y' with hzdef
  have hle1 : ∀ f ∈ R', w f ≤ 1 := by
    rw [hR']; exact centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C.valuation_le_one hf) hs)
  have hCR : C.R ≤ R' := by rw [hR']; exact le_sup_left.trans (le_centerSubalgebra _)
  have hBR : C.R ⊔ Algebra.adjoin k (s : Set Ω) ≤ R' := by rw [hR']; exact le_centerSubalgebra _
  have hz1 : ∀ i, w (z i) < 1 := by rintro (i|j); exacts [(hx i).2, (hy j).2]
  have hI : ∀ f, MemIdealSpan R' z f → w f < 1 := fun f hf => MemIdealSpan.valuation_lt_one hle1 hz1 hf
  have hcong : ∀ g ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω), ∃ g₀ ∈ C.R, MemIdealSpan R' z (g - g₀) := by
    intro g hg
    have : C.R ⊔ Algebra.adjoin k (s : Set Ω) ≤ CongruenceModIdeal.congModIdeal C.R R' z hCR := by
      refine sup_le (fun g hg => ⟨hCR hg, g, hg, by rw [sub_self]; exact MemIdealSpan.zero⟩) ?_
      rw [Algebra.adjoin_le_iff]
      intro a ha
      obtain ⟨a₀, ha₀, h⟩ := hz a (Finset.mem_coe.mp ha)
      exact ⟨hBR ((le_sup_right : Algebra.adjoin k (s : Set Ω) ≤ _) (Algebra.subset_adjoin ha)),
        a₀, ha₀, h⟩
    exact (this hg).2
  have hsmall : ∀ g ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω), w g < 1 → MemIdealSpan R' z g := by
    intro g hg h1
    obtain ⟨g₀, hg₀, hd⟩ := hcong g hg
    have h0 : w g₀ < 1 := by
      have : g₀ = g - (g - g₀) := by ring
      rw [this]; exact Valuation.map_sub_lt _ h1 (hI _ hd)
    have h2 : MemIdealSpan R' z g₀ := MemIdealSpan.trans hCR hxy (C.memIdealSpan_params hg₀ h0)
    have : g = (g - g₀) + g₀ := by ring
    rw [this]; exact hd.add h2
  have hmemR' : ∀ f ∈ R', ∃ g ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω),
      ∃ h ∈ C.R ⊔ Algebra.adjoin k (s : Set Ω), w h = 1 ∧ f = g / h := by
    intro f hf; rw [hR'] at hf; exact hf
  have hden : ∀ f ∈ R', ∃ f₀ ∈ C.R, w (f - f₀) < 1 := by
    intro f hf
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hmemR' f hf
    obtain ⟨g₀, hg₀, hdg⟩ := hcong g hg
    obtain ⟨h₀, hh₀, hdh⟩ := hcong h hh
    have hh₀1 : w h₀ = 1 := by
      have : h₀ = h - (h - h₀) := by ring
      rw [this, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hI _ hdh), h1]
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    have hh₀0 : h₀ ≠ 0 := by rintro rfl; simp at hh₀1
    refine ⟨g₀ / h₀, by rw [div_eq_mul_inv]; exact mul_mem hg₀ (C.inv_mem hh₀ hh₀1), ?_⟩
    have hnum : MemIdealSpan R' z (h₀ * (g - g₀) - g₀ * (h - h₀)) :=
      (hdg.mul_left (hCR hh₀)).sub (hdh.mul_left (hCR hg₀))
    have e : g / h - g₀ / h₀ = (h₀ * (g - g₀) - g₀ * (h - h₀)) * (h * h₀)⁻¹ := by
      field_simp; ring
    rw [e, map_mul, map_inv₀, map_mul, h1, hh₀1]; simpa using hI _ hnum
  have hmax : ∀ f ∈ R', w f < 1 → MemIdealSpan R' z f := by
    intro f hf h1
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hmemR' f hf
    have hg1 : w g < 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
    have hinv : h⁻¹ ∈ R' := by rw [hR']; exact inv_mem_centerSubalgebra (le_centerSubalgebra _ hh) hh1
    rw [div_eq_mul_inv, mul_comm]; exact (hsmall g hg hg1).mul_left hinv
  have hq0 : ringExpChar Ω ≠ 0 := (Fact.out : (ringExpChar Ω).Prime).ne_zero
  obtain ⟨κ₀, B, hB, hRB⟩ := C.exists_isAffineModel
  have e : R' = centerSubalgebra w (B ⊔ Algebra.adjoin k (s : Set Ω)) := by rw [hR', hRB, centerSubalgebra_sup_centerSubalgebra]
  subst e
  obtain ⟨C', h1, h2, h3⟩ := exists_valuationChart_centerSubalgebra_eq hk (hB.sup_adjoin hw s hs) (W := C.W) hx hy (fun l => hCR (C.W_mem l)) hmax hvi hr
    (fun f hf => by
      obtain ⟨f₀, hf₀, hd⟩ := hden f hf
      obtain ⟨g, hg, hv⟩ := C.res_pb f₀ hf₀
      refine ⟨g, fun I => hCR (hg I), ?_⟩
      have := Valuation.map_add_lt _ hd hv
      rwa [sub_add_sub_cancel] at this)
    (fun g hg hv I => by
      choose g₀ hg₀ hd using fun I => hden (g I) (hg I)
      have h1 : w (∑ I, pMonomial (ringExpChar Ω) C.W I * (g I - g₀ I) ^ ringExpChar Ω) < 1 := by
        refine Valuation.map_sum_lt _ one_ne_zero fun I _ => ?_
        rw [map_mul, map_pow]
        exact mul_lt_one_of_nonneg_of_lt_one_right
          (C.valuation_le_one (Subalgebra.prod_mem _ fun i _ => C.R.pow_mem (C.W_mem i) _)) zero_le (pow_lt_one₀ zero_le (hd I) hq0)
      have h2 := Valuation.map_sub_lt _ hv h1
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib, sub_sub_cancel] at h2
      have := Valuation.map_add_lt _ (hd I) (C.res_pind g₀ hg₀ h2 I)
      rwa [sub_add_cancel] at this) hint hdim
  refine ⟨C', h1, h2, h3, fun κ hκ => ?_⟩
  obtain ⟨B', hB', hRB'⟩ := (isCenterOfFiniteType_iff C κ).1 hκ
  exact (isCenterOfFiniteType_iff C' κ).2 ⟨_, hB'.sup_adjoin hw s hs, by rw [h1, hR', hRB', centerSubalgebra_sup_centerSubalgebra]⟩

namespace LaurentMonomials
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
theorem valuation_laurentMonomial (w : Valuation Ω ℝ≥0) {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) :
    w (laurentMonomial u a) = ∏ i, w (u i) ^ a i := by
  simp [laurentMonomial, map_prod, map_zpow₀]

theorem laurentMonomial_div_prod_mem {ι : Type} [Fintype ι] {u : ι → Ω} {R : Subalgebra k Ω} (hu0 : ∀ i, u i ≠ 0)
    (hu : ∀ i, u i ∈ R) {n : ι → ℤ} (hn : ∀ i, 0 < n i) : laurentMonomial u n / ∏ i, u i ∈ R := by
  have h1 : laurentMonomial u (n - 1) * laurentMonomial u 1 = laurentMonomial u n := by rw [← laurentMonomial_add hu0, sub_add_cancel]
  have m1 : laurentMonomial u 1 = ∏ i, u i := by simp [laurentMonomial]
  have hp : ∏ i, u i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hu0 i)
  rw [← h1, m1, mul_div_assoc, div_self hp, mul_one]
  exact laurentMonomial_mem hu (fun i => by simp only [Pi.sub_apply, Pi.one_apply]; linarith [hn i])

theorem exists_laurentMonomial_eq_mul {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Ω} {R : Subalgebra k Ω}
    (hu0 : ∀ i, u i ≠ 0) (hu : ∀ i, u i ∈ R) {n : ι → ℤ} (hn : ∀ i, 0 < n i) (j : ι) :
    ∃ q ∈ R, laurentMonomial u n = q * u j := by
  refine ⟨laurentMonomial u (n - Pi.single j 1), laurentMonomial_mem hu (fun i => ?_), ?_⟩
  · have := hn i
    by_cases h : i = j
    · subst h; simp; omega
    · simp [h]; omega
  · rw [← laurentMonomial_single (u := u) j, ← laurentMonomial_add hu0, sub_add_cancel]

end LaurentMonomials

theorem exists_basis_laurentMonomial_multiplicativelyIndependent {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) :
    ∀ (ι : Type) [Fintype ι] (u : ι → Ω), (∀ i, u i ≠ 0) → ∀ S : Finset (ι → ℤ), (∀ a ∈ S, w (laurentMonomial u a) < 1) →
    ∃ (r c : ℕ) (b : Module.Basis (Fin r ⊕ Fin c) ℤ (ι → ℤ)), r + c = Fintype.card ι ∧
      Desingularization.MultiplicativelyIndependentValues w (fun j : Fin r => laurentMonomial u (b (.inl j))) ∧ (∀ j, w (laurentMonomial u (b (.inl j))) < 1) ∧
      (∀ l, w (laurentMonomial u (b (.inr l))) = 1) ∧ (∀ a ∈ S, ∀ j, 0 < b.repr a (.inl j)) ∧
      (∀ a, w (laurentMonomial u a) = 1 → ∀ j, b.repr a (.inl j) = 0) ∧
      ∀ a, laurentMonomial u a = laurentMonomial (fun j => laurentMonomial u (b j)) (b.repr a) :=
  Desingularization.LogResolution.LocalUniformizationCharts.existsMonomialBasis_of_existsPositiveLatticeBasis (Desingularization.LogResolution.LocalUniformizationCharts.existsPositiveLatticeBasis_of_perronPositiveBasis Desingularization.LogResolution.LocalUniformizationCharts.perronPositiveBasis)

theorem existsToricRefinement_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ExistsToricRefinement k Ω w := by
  have hE := existsChartExtSameResidue_of_charP (w := w) p hk
  classical
  intro K C Ψ hΨ
  have hex : ∀ ψ : Ψ, ∃ e ∈ C.R, w e = 1 ∧ ∃ a : Fin C.r → ℤ, (ψ : Ω) = e * laurentMonomial C.x a :=
    fun ψ => hΨ ψ ψ.2
  choose e he he1 a ha using hex
  let S0 : Finset (Fin C.r → ℤ) := Finset.univ.image a ∪
    (Finset.univ ×ˢ Finset.univ).image (fun p : Ψ × Ψ => a p.1 - a p.2) ∪
    Finset.univ.image (fun i => Pi.single i 1)
  let S := S0.filter (fun b => w (laurentMonomial C.x b) < 1)
  obtain ⟨r'', c'', b, hrc, hvi, hlt, hker, hpos, -, hmon⟩ :=
    exists_basis_laurentMonomial_multiplicativelyIndependent w (Fin C.r) C.x C.monomialCoords_ne_zero S (fun a ha => (Finset.mem_filter.mp ha).2)
  have hc0 : c'' = 0 := by
    by_contra hne
    obtain ⟨l⟩ : Nonempty (Fin c'') := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
    exact b.ne_zero (.inr l) (C.valIndep.2 _ (by rw [← LaurentMonomials.valuation_laurentMonomial]; exact hker l))
  subst hc0
  have hr : r'' = C.r := by simpa using hrc
  have hdec : ∀ a', laurentMonomial C.x a' = laurentMonomial (fun j => laurentMonomial C.x (b (.inl j))) (fun j => b.repr a' (.inl j)) := by
    intro a'; rw [hmon a']; simp [laurentMonomial, Fintype.prod_sum_type]
  set x' : Fin r'' → Ω := fun j => laurentMonomial C.x (b (.inl j)) with hx'def
  have hx'0 : ∀ j, x' j ≠ 0 := fun j => laurentMonomial_ne_zero C.monomialCoords_ne_zero _
  have hx'K : ∀ j, x' j ∈ K := fun j =>
    prod_mem (fun i _ => zpow_mem (C.mem_of_mem_centerRing (C.x_mem i).1) _)
  let s : Finset Ω := Finset.univ.image x'
  have hs_coe : (s : Set Ω) = Set.range x' := by simp [s]
  have hKs : K = K ⊔ IntermediateField.adjoin k (s : Set Ω) := by
    refine le_antisymm le_sup_left (sup_le le_rfl ?_)
    rw [IntermediateField.adjoin_le_iff, hs_coe]
    rintro _ ⟨j, rfl⟩; exact hx'K j
  set R' := centerSubalgebra w (C.R ⊔ Algebra.adjoin k (s : Set Ω)) with hR'def
  have hx'R' : ∀ j, x' j ∈ R' := fun j => le_centerSubalgebra _
    ((le_sup_right : Algebra.adjoin k (s : Set Ω) ≤ _) (Algebra.subset_adjoin (by rw [hs_coe]; exact ⟨j, rfl⟩)))
  have hCR' : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  have hmemS : ∀ a', a' ∈ S0 → w (laurentMonomial C.x a') < 1 → a' ∈ S := fun a' h1 h2 =>
    Finset.mem_filter.mpr ⟨h1, h2⟩
  have hsing : ∀ i, ∀ j, 0 < b.repr (Pi.single i 1) (.inl j) := fun i => hpos _ (hmemS _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    (by rw [laurentMonomial_single]; exact (C.x_mem i).2))
  obtain ⟨C', hC'R, hC'xy, hC'W, -⟩ := hE K K C s r'' C.c x' C.y R' hKs rfl
    (by intro z hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz; exact (hlt j).le)
    (fun j => ⟨hx'R' j, hlt j⟩) (fun j => ⟨hCR' (C.y_mem j).1, (C.y_mem j).2⟩)
    (by
      intro z hz; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨0, zero_mem _, by rw [sub_zero]; exact MemIdealSpan.apply (Sum.inl j)⟩)
    (by
      rintro (i|j)
      · have h0 : 0 < r'' := hr ▸ (Fin.pos i)
        obtain ⟨q, hq, hqe⟩ := LaurentMonomials.exists_laurentMonomial_eq_mul hx'0 hx'R' (hsing i) ⟨0, h0⟩
        have : C.params (.inl i) = q * Sum.elim x' C.y (.inl ⟨0, h0⟩) := by
          simp only [ValuationChart.params, Sum.elim_inl]; rw [← laurentMonomial_single (u := C.x) i, hdec, hqe]
        rw [this]; exact (MemIdealSpan.apply _).mul_left hq
      · exact MemIdealSpan.apply (Sum.inr j))
    hvi (hr.trans C.r_eq) (fun f hf h1 => by
      obtain ⟨G, hG, hc, hv⟩ := C.res_int f hf h1
      exact ⟨G, hG, fun i => hCR' (hc i), hv⟩) (by rw [hr]; exact hasPDegree_sum_numCoords p C)
  have hCRC' : C.R ≤ C'.R := hC'R ▸ hCR'
  have hx'R : ∀ j, x' j ∈ C'.R := fun j => hC'R ▸ hx'R' j
  have hmonC' : ∀ a', C'.IsMonomial (laurentMonomial C.x a') := fun a' =>
    hC'xy.isMonomial_iff.2 ⟨1, one_mem _, map_one _, _, by rw [one_mul, hdec a']⟩
  have hsees : ∀ (e0 : Ω) (a' : Fin C.r → ℤ), e0 ∈ C.R → w e0 = 1 →
      (w (laurentMonomial C.x a') < 1 → a' ∈ S) → C'.IsAdaptedMonomial (e0 * laurentMonomial C.x a') := by
    intro e0 a' he0 he01 hS
    have hw' : w (e0 * laurentMonomial C.x a') = w (laurentMonomial C.x a') := by rw [map_mul, he01, one_mul]
    have hm : C'.IsMonomial (e0 * laurentMonomial C.x a') := (C'.isMonomial_of_valuation_eq_one (hCRC' he0) he01).mul (hmonC' a')
    refine ⟨hm, fun h1 => ?_, fun h1 => ?_⟩
    · rcases h1.lt_or_eq with h | h
      · rw [hw'] at h
        exact mul_mem (hCRC' he0) (by rw [hdec a']; exact laurentMonomial_mem hx'R (fun j => (hpos a' (hS h) j).le))
      · exact hm.mem_centerRing_of_valuation_eq_one h
    · rw [hw'] at h1
      rw [hC'xy.isMultipleOfFullMonomial_iff, mul_div_assoc]
      exact mul_mem (hCRC' he0) (by rw [hdec a']; exact LaurentMonomials.laurentMonomial_div_prod_mem hx'0 hx'R (hpos a' (hS h1)))
  obtain ⟨hr', hc', hxe, hye⟩ := hC'xy
  suffices H : C.IsDominatedBy C' ∧ (∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ) ∧ (∀ ψ ∈ Ψ, ∀ φ ∈ Ψ, C'.IsAdaptedMonomial (ψ / φ)) ∧ (∀ i, ∃ a, C'.x i = laurentMonomial C.x a) ∧
      C'.HasParams C'.x C.y ∧ C'.HasResidueCoords C.W ∧ C'.R = centerSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range C'.x)) from
    ⟨C', H.1, H.2.1, fun ψ hψ φ hφ hle => (H.2.2.1 ψ hψ φ hφ).2.1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ hle zero_le), H.2.2⟩
  refine ⟨⟨?_, fun i => ?_⟩, fun ψ hψ => ?_, fun ψ hψ φ hφ => ?_, fun i => ⟨b (.inl (Fin.cast hr' i)), hxe i⟩,
    ⟨rfl, hc', fun i => rfl, hye⟩, hC'W, ?_⟩
  · obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenIn C.R
    refine C'.hasMonomialDenominators_of_eq_centerSubalgebra hC'R hCRC' (fun g hg => (hD g).1 ?_)
    refine (sup_le hAD ?_ : C.R ⊔ Algebra.adjoin k (s : Set Ω) ≤ D) hg
    rw [Algebra.adjoin_le_iff, hs_coe]
    rintro _ ⟨j, rfl⟩
    refine (hD _).2 ⟨laurentMonomial C.x (fun i => max (-(b (.inl j) i)) 0), laurentMonomial_mem (fun i => (C.x_mem i).1)
      (fun i => le_max_right _ _), hmonC' _, ?_⟩
    rw [hx'def]; dsimp only; rw [← laurentMonomial_add C.monomialCoords_ne_zero]
    exact laurentMonomial_mem (fun i => (C.x_mem i).1) (fun i => by simp only [Pi.add_apply]; omega)
  · rw [← laurentMonomial_single (u := C.x) i]; exact hmonC' _
  · have := hsees (e ⟨ψ, hψ⟩) (a ⟨ψ, hψ⟩) (he _) (he1 _) (fun h => hmemS _
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_univ _, rfl⟩))) h)
    rwa [← ha ⟨ψ, hψ⟩] at this
  · have he0 : e ⟨ψ, hψ⟩ * (e ⟨φ, hφ⟩)⁻¹ ∈ C.R := mul_mem (he _) (C.inv_mem (he _) (he1 _))
    have he01 : w (e ⟨ψ, hψ⟩ * (e ⟨φ, hφ⟩)⁻¹) = 1 := by rw [map_mul, map_inv₀, he1, he1, inv_one, mul_one]
    have := hsees _ (a ⟨ψ, hψ⟩ - a ⟨φ, hφ⟩) he0 he01 (fun h => hmemS _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(⟨ψ, hψ⟩, ⟨φ, hφ⟩), Finset.mem_univ _, rfl⟩))) h)
    have hq : ψ / φ = e ⟨ψ, hψ⟩ * (e ⟨φ, hφ⟩)⁻¹ * laurentMonomial C.x (a ⟨ψ, hψ⟩ - a ⟨φ, hφ⟩) := by
      rw [sub_eq_add_neg, laurentMonomial_add C.monomialCoords_ne_zero, laurentMonomial_neg]
      conv_lhs => rw [show ψ = ((⟨ψ, hψ⟩ : Ψ) : Ω) from rfl, ha, show φ = ((⟨φ, hφ⟩ : Ψ) : Ω) from rfl, ha]
      rw [div_eq_mul_inv, mul_inv]; ring
    rw [hq]; exact this
  · rw [hC'R, hR'def, hs_coe]
    congr 3
    ext z; constructor
    · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hr'.symm j, by rw [hxe]; simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨Fin.cast hr' i, (hxe i).symm⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
