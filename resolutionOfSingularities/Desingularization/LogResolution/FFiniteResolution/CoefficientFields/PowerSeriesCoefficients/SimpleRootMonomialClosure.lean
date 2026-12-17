import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace MonomialCompletionOfClosure
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ y : R, w (y : Ω) ≤ 1)
  {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)

theorem isMonomialInCompletion_inv {m : Ω} (hm : IsMonomialInCompletion w R x m) : IsMonomialInCompletion w R x m⁻¹ := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hm
  refine ⟨e⁻¹, hei, inv_ne_zero he0, by simpa using he, -a, ?_⟩
  rw [mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

include hw hx0 in
theorem isMonomialInCompletion_pow {m : Ω} (hm : IsMonomialInCompletion w R x m) (k : ℕ) : IsMonomialInCompletion w R x (m ^ k) := by
  induction k with
  | zero => simpa using isMonomialInCompletion_one w R x
  | succ k ih => rw [pow_succ]; exact isMonomialInCompletion_mul w R hw x hx0 ih hm

include hw hx0 in
theorem isMonomialInCompletion_zpow {m : Ω} (hm : IsMonomialInCompletion w R x m) (z : ℤ) : IsMonomialInCompletion w R x (m ^ z) := by
  cases z with
  | ofNat k => rw [Int.ofNat_eq_coe, zpow_natCast]; exact isMonomialInCompletion_pow w R hw x hx0 hm k
  | negSucc k => rw [zpow_negSucc]; exact isMonomialInCompletion_inv w R x (isMonomialInCompletion_pow w R hw x hx0 hm _)

include hw hx0 in
theorem isMonomialInCompletion_prod_zpow {k : ℕ} (y : Fin k → Ω) (hy : ∀ i, IsMonomialInCompletion w R x (y i)) (a : Fin k → ℤ) :
    IsMonomialInCompletion w R x (∏ i, y i ^ a i) :=
  Finset.prod_induction _ (IsMonomialInCompletion w R x) (fun _ _ ha hb => isMonomialInCompletion_mul w R hw x hx0 ha hb) (isMonomialInCompletion_one w R x)
    (fun i _ => isMonomialInCompletion_zpow w R hw x hx0 (hy i) (a i))

include hw hx0 in
theorem isMonomialInCompletion_of_isUnitTimesMonomial {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : Subalgebra κ l) {k : ℕ} (y : Fin k → S)
    (hS : ∀ g : S, (((g : S) : l) : Ω) ∈ adicCompletion w R) (hy : ∀ i, IsMonomialInCompletion w R x (((y i : S) : l) : Ω)) {g : l}
    (hg : Desingularization.IsUnitTimesMonomial S y g) : IsMonomialInCompletion w R x (g : Ω) := by
  obtain ⟨e, a, rfl⟩ := hg
  have hc : (((((e : S) : l) * ∏ i, ((y i : S) : l) ^ a i : l)) : Ω) =
      (((e : S) : l) : Ω) * ∏ i, (((y i : S) : l) : Ω) ^ a i := by push_cast; rfl
  rw [hc]
  have he0 : (((e : S) : l) : Ω) ≠ 0 := by
    intro h
    have h1 : ((e : S) : l) = 0 := by exact_mod_cast h
    have h2 : (e : S) = 0 := Subtype.ext h1
    exact e.ne_zero h2
  have hinv : (((e : S) : l) : Ω)⁻¹ = ((((e⁻¹ : Sˣ) : S) : l) : Ω) := by
    have h3 : (((((e⁻¹ : Sˣ) : S) : l) : Ω)) * (((e : S) : l) : Ω) = 1 := by
      have : ((e⁻¹ : Sˣ) : S) * (e : S) = 1 := e.inv_mul
      calc (((((e⁻¹ : Sˣ) : S) : l) : Ω)) * (((e : S) : l) : Ω)
          = (((((e⁻¹ : Sˣ) : S) * (e : S) : S) : l) : Ω) := by push_cast; rfl
        _ = 1 := by rw [this]; simp
    exact (eq_inv_of_mul_eq_one_left h3).symm
  exact isMonomialInCompletion_unit_mul w R hw x (isMonomialInCompletion_prod_zpow w R hw x hx0 _ hy a) (hS _) he0 (by rw [hinv]; exact hS _)

end

theorem exists_mul_pow_mem_of_mem_closure_div {Ω : Type u} [Field Ω] (T : Subring Ω) {b : Ω} (hb : b ∈ T) (hb0 : b ≠ 0) {s : Set Ω}
    (hs : s ⊆ T) {g : Ω} (hg : g ∈ Subring.closure ((T : Set Ω) ∪ (fun a => a / b) '' s)) :
    ∃ k : ℕ, g * b ^ k ∈ T := by
  induction hg using Subring.closure_induction with
  | mem z hz =>
    rcases hz with hz | ⟨a, ha, rfl⟩
    · exact ⟨0, by simpa using hz⟩
    · exact ⟨1, by rw [pow_one, div_mul_cancel₀ _ hb0]; exact hs ha⟩
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add z y _ _ hz hy =>
    obtain ⟨k1, h1⟩ := hz
    obtain ⟨k2, h2⟩ := hy
    refine ⟨k1 + k2, ?_⟩
    have : (z + y) * b ^ (k1 + k2) = z * b ^ k1 * b ^ k2 + y * b ^ k2 * b ^ k1 := by ring
    rw [this]
    exact T.add_mem (T.mul_mem h1 (T.pow_mem hb _)) (T.mul_mem h2 (T.pow_mem hb _))
  | neg z _ hz =>
    obtain ⟨k, h⟩ := hz
    exact ⟨k, by rw [neg_mul]; exact T.neg_mem h⟩
  | mul z y _ _ hz hy =>
    obtain ⟨k1, h1⟩ := hz
    obtain ⟨k2, h2⟩ := hy
    refine ⟨k1 + k2, ?_⟩
    have : (z * y) * b ^ (k1 + k2) = (z * b ^ k1) * (y * b ^ k2) := by ring
    rw [this]; exact T.mul_mem h1 h2

theorem exists_mul_pow_mem_of_mem_sup_adjoin_div {Ω : Type u} [Field Ω] {κ : Subfield Ω} {l : IntermediateField κ Ω} (A : Subalgebra κ l)
    {b : l} (hb0 : b ≠ 0) (s : Finset l) (hs : ∀ a ∈ s, a ∈ A) {g : l}
    (hg : g ∈ A ⊔ Algebra.adjoin κ ((fun a => a / b) '' (s : Set l))) (hb : b ∈ A) : ∃ k : ℕ, g * b ^ k ∈ A := by
  let P : Subalgebra κ l :=
    { carrier := {g | ∃ k : ℕ, g * b ^ k ∈ A}
      mul_mem' := by
        rintro z y ⟨k1, h1⟩ ⟨k2, h2⟩
        refine ⟨k1 + k2, ?_⟩
        have : (z * y) * b ^ (k1 + k2) = (z * b ^ k1) * (y * b ^ k2) := by ring
        rw [this]; exact A.mul_mem h1 h2
      one_mem' := ⟨0, by simpa using A.one_mem⟩
      add_mem' := by
        rintro z y ⟨k1, h1⟩ ⟨k2, h2⟩
        refine ⟨k1 + k2, ?_⟩
        have : (z + y) * b ^ (k1 + k2) = z * b ^ k1 * b ^ k2 + y * b ^ k2 * b ^ k1 := by ring
        rw [this]
        exact A.add_mem (A.mul_mem h1 (A.pow_mem hb _)) (A.mul_mem h2 (A.pow_mem hb _))
      zero_mem' := ⟨0, by simpa using A.zero_mem⟩
      algebraMap_mem' := fun c => ⟨0, by simpa using A.algebraMap_mem c⟩ }
  have hAP : A ≤ P := fun z hz => ⟨0, by simpa using hz⟩
  have hadj : Algebra.adjoin κ ((fun a => a / b) '' (s : Set l)) ≤ P := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨1, by rw [pow_one, div_mul_cancel₀ _ hb0]; exact hs a ha⟩
  exact (sup_le hAP hadj) hg

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) {r : ℕ} (x : Fin r → Ω)

theorem mem_of_mem_localization {κ : Subfield Ω} {l : IntermediateField κ Ω} (S B : Subalgebra κ l)
    (hloc : ∀ f : l, f ∈ S ↔ ∃ g ∈ B, ∃ h ∈ B, Desingularization.restrict w l h = 1 ∧ f = g / h) (Dset : Set Ω)
    (hS : ∀ f : l, f ∈ S → (f : Ω) ∈ adicCompletion w R) (hB : ∀ g : l, g ∈ B → (g : Ω) ∈ Dset)
    (hQ : ∀ f g : Ω, f ∈ Dset → g ∈ Dset → IsMonomialInCompletion w R x g → f / g ∈ adicCompletion w R → f / g ∈ Dset) :
    ∀ f : l, f ∈ S → (f : Ω) ∈ Dset := by
  intro f hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := (hloc f).mp hf
  have h1' : w (h : Ω) = 1 := h1
  have h0 : (h : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at h1'; exact zero_ne_one h1'
  have hhS : h ∈ S := (hloc h).mpr ⟨h, hh, 1, B.one_mem, map_one _, (div_one h).symm⟩
  have hinvS : h⁻¹ ∈ S := (hloc _).mpr ⟨1, B.one_mem, h, hh, h1, (one_div h).symm⟩
  have hd : ((g / h : l) : Ω) = (g : Ω) / (h : Ω) := map_div₀ l.val g h
  have hi : ((h⁻¹ : l) : Ω) = (h : Ω)⁻¹ := map_inv₀ l.val h
  rw [hd]
  refine hQ _ _ (hB g hg) (hB h hh) ⟨(h : Ω), hS h hhS, h0, by rw [← hi]; exact hS _ hinvS, 0, by simp⟩ ?_
  rw [← hd]; exact hS _ hf

end

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_centerRing_of_mem_ambientSubring {σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {f : Ω} (hf : f ∈ σ.ch.ambientSubring) : f ∈ σ.centerSubring :=
  Subring.subset_closure ⟨f, (le_sup_left : σ.ch.S.map σ.l.val ≤ σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U}) hf,
    1, Subalgebra.one_mem _, map_one w, (div_one f).symm⟩

theorem U_mem_centerRing (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : σ.U ∈ σ.centerSubring :=
  Subring.subset_closure ⟨σ.U, (le_sup_right : Algebra.adjoin σ.κ {σ.U} ≤ σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U})
    (Algebra.subset_adjoin rfl), 1, Subalgebra.one_mem _, map_one w, (div_one _).symm⟩

end MonomialCompletionOfClosure

variable (p : ℕ) [Fact p.Prime]

def SimpleRootMemMonomialFractionClosure : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) {n : ℕ} (τ : Fin n → Ω) (d : RegularLocalChartData p w κ τ) (A : Subring Ω),
      (A : Set Ω) ⊆ adicCompletion w d.R.toSubring →
      ∀ (U c β' : Ω) (f : Polynomial Ω),
        U ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) →
        (∀ i, f.coeff i ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
        f.eval c = 0 → (derivative f).eval c ≠ 0 → (∀ z, f.eval z = 0 → z ≠ c → w (U - c) < w (c - z)) →
        U - c ∈ adicCompletion w d.R.toSubring →
        IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) β' → w β' = w (U - c) →
        (U - c) / β' ∈ adicCompletion w d.R.toSubring →
        IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ((derivative f).eval c) →
        QuotientsOfPairsIntegral d {pr | ∃ j, 2 ≤ j ∧ pr = (β' ^ (j - 1) * (hasseDeriv j f).eval c, (derivative f).eval c)} →
        c ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))

variable {p}

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialCompletionOfClosure Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem chartedClosureStableUnderStepKind_of_simpleRootMem (hRA : SimpleRootMemMonomialFractionClosure.{u} p) :
    ChartedClosureStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRecentreStepFull p w σ σ' rc) := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc hrel κ N τ d A₀ β β' βb hA hM1 hM1' hM3 hM3' _ hNP hD
  have hrel' : IsRecentreStepFull p w σ σ' rc := hrel
  obtain ⟨hk, href, _hκ, hcoef, _hlam, hfc, hdf, hroots, _hdist, _hl, hU', hSp, _hcR, hDen, hmSp, _hmy, _hmc, _hmD, hmdf⟩ :=
    hrel'
  obtain ⟨Ds, hDs, -⟩ := existsSubringClosure p Ω w hc κ τ d A₀ hA
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hQ := divMonomialMemClosure p Ω w hc κ τ d A₀ hA
  have hDs' : ∀ z, z ∈ Ds ↔ z ∈ monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
    intro z; rw [← hDs]; rfl
  have hR' : ∀ f ∈ σ'.ch.ambientSubring, f ∈ adicCompletion w d.R.toSubring :=
    fun f hf => hM1'.1 (mem_adicCompletion_of_mem w _ (mem_centerRing_of_mem_ambientSubring hf))
  have hS'h : ∀ g : σ'.l, g ∈ σ'.ch.S → (g : Ω) ∈ adicCompletion w d.R.toSubring :=
    fun g hg => hR' _ (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩)
  have hmono' : ∀ {g : σ'.l}, Desingularization.IsUnitTimesMonomial σ'.ch.S σ'.ch.x g →
      IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (g : Ω) :=
    fun hg => isMonomialInCompletion_of_isUnitTimesMonomial w _ hw _ hx0 σ'.ch.S σ'.ch.x (fun g => hS'h _ g.2) hM1'.2 hg
  have hmonoIn : ∀ {g : Ω}, IsMonomialInChart p w σ'.ch g → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g := by
    rintro g ⟨gl, rfl, hg⟩; exact hmono' hg
  obtain ⟨⟨-, ⟨s, b, hsA, hbA, hbm, hBle, hloc⟩, -⟩, -⟩ := href
  have hSph : ∀ g : σ.l, g ∈ rc.Sp.S → (g : Ω) ∈ adicCompletion w d.R.toSubring :=
    fun g hg => hR' _ (hSp (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩))
  have hbM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b : Ω) :=
    isMonomialInCompletion_of_isUnitTimesMonomial w _ hw _ hx0 rc.Sp.S rc.Sp.x (fun g => hSph _ g.2) (fun i => hmonoIn (hmSp i)) hbm
  have hb0 : b ≠ 0 := fun h0 => ne_zero_of_isMonomialInCompletion w _ _ hx0 hbM (by rw [h0]; rfl)
  have hBD : ∀ z : σ.l, z ∈ σ.ch.B → (z : Ω) ∈ Ds := by
    intro z hz
    have hzS : z ∈ σ.ch.S := (σ.ch.loc z).mpr ⟨z, hz, 1, σ.ch.B.one_mem, map_one _, (div_one z).symm⟩
    exact (hDs' _).mpr (hD.1 (Subalgebra.mem_map.mpr ⟨z, hzS, rfl⟩))
  have hQs : ∀ f g : Ω, f ∈ (Ds : Set Ω) → g ∈ (Ds : Set Ω) → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g →
      f / g ∈ adicCompletion w d.R.toSubring → f / g ∈ (Ds : Set Ω) := by
    intro f g hf hg hgm hfg
    exact (hDs' _).mpr (hQ f g ((hDs' _).mp hf) ((hDs' _).mp hg) hgm hfg)
  have hBn : ∀ g : σ.l, g ∈ σ.ch.B ⊔ Algebra.adjoin σ.κ ((fun a => a / b) '' (s : Set σ.l)) → (g : Ω) ∈ Ds := by
    intro g hg
    obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_mem_sup_adjoin_div σ.ch.B hb0 s hsA hg hbA
    have hgS : g ∈ rc.Sp.S := (hloc g).mpr ⟨g, hg, 1, Subalgebra.one_mem _, map_one _, (div_one g).symm⟩
    have he : (g : Ω) = ((g * b ^ k : σ.l) : Ω) / (b : Ω) ^ k := by
      show (g : Ω) = σ.l.val (g * b ^ k) / σ.l.val b ^ k
      rw [map_mul, map_pow]
      show (g : Ω) = (g : Ω) * (b : Ω) ^ k / (b : Ω) ^ k
      rw [mul_div_assoc, div_self (pow_ne_zero _ (fun h => hb0 (Subtype.ext h))), mul_one]
    rw [he]
    refine hQs _ _ (hBD _ hk) ?_ (isMonomialInCompletion_pow w _ hw _ hx0 hbM k) ?_
    · have := hBD _ (σ.ch.B.pow_mem hbA k)
      have e2 : ((b ^ k : σ.l) : Ω) = (b : Ω) ^ k := map_pow σ.l.val b k
      rw [e2] at this; exact this
    · rw [← he]; exact hSph _ hgS
  have hSpD : ∀ f ∈ rc.Sp.ambientSubring, f ∈ Ds := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hf
    exact mem_of_mem_localization w d.R.toSubring _ rc.Sp.S _ hloc (Ds : Set Ω) hSph hBn hQs g hg
  have hUc : σ.U - rc.c ∈ adicCompletion w d.R.toSubring := by
    rw [← hU']; exact hM1'.1 (mem_adicCompletion_of_mem w _ (U_mem_centerRing σ'.toUniformizationState))
  have hcD : rc.c ∈ Ds := by
    refine (hDs' _).mpr (hRA Ω w hc κ τ d A₀ hA σ.U rc.c β' rc.f hD.2 (fun i => (hDs' _).mp (hSpD _ (hcoef i)))
      hfc hdf hroots hUc hM3'.1 (by rw [hM3'.2.1]; exact congrArg w hU') (by rw [← hU']; exact hM3'.2.2)
      (hmonoIn hmdf) ?_)
    rintro pr ⟨j, hj, rfl⟩
    exact hNP _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, Or.inr ⟨j, hj, rfl⟩⟩)))))))
  refine ⟨?_, ?_⟩
  · obtain ⟨s', b', hs', hb', ⟨bl, hbl, hblm⟩, hB'⟩ := hDen
    set T := Subring.closure (((rc.Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∪ {rc.c}) with hT
    have hTD : T ≤ Ds := by
      refine Subring.closure_le.mpr ?_
      rintro z (hz | hz)
      · obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hz
        have hgS : g ∈ rc.Sp.S := (rc.Sp.loc g).mpr ⟨g, hg, 1, rc.Sp.B.one_mem, map_one _, (div_one g).symm⟩
        exact hSpD _ (Subalgebra.mem_map.mpr ⟨g, hgS, rfl⟩)
      · rw [Set.mem_singleton_iff.mp hz]; exact hcD
    have hb'M : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) b' := hbl ▸ hmono' hblm
    have hb'0 : b' ≠ 0 := fun h0 => ne_zero_of_isMonomialInCompletion w _ _ hx0 hb'M h0
    have hB'D : ∀ g : σ'.l, g ∈ σ'.ch.B → (g : Ω) ∈ Ds := by
      intro g hg
      have hgS : g ∈ σ'.ch.S := (σ'.ch.loc g).mpr ⟨g, hg, 1, σ'.ch.B.one_mem, map_one _, (div_one g).symm⟩
      have hgc : (g : Ω) ∈ Subring.closure ((T : Set Ω) ∪ (fun a => a / b') '' (s' : Set Ω)) :=
        Subring.closure_mono (Set.union_subset_union_left _ Subring.subset_closure)
          (hB' (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩))
      obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_mem_closure_div T hb' hb'0 (fun a ha => hs' a ha) hgc
      have he : (g : Ω) = ((g : Ω) * b' ^ k) / b' ^ k := by
        rw [mul_div_assoc, div_self (pow_ne_zero _ hb'0), mul_one]
      rw [he]
      refine hQs _ _ (hTD hk) (hTD (T.pow_mem hb' k)) (isMonomialInCompletion_pow w _ hw _ hx0 hb'M k) ?_
      rw [← he]; exact hS'h _ hgS
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp hf
    exact (hDs' _).mp (mem_of_mem_localization w d.R.toSubring _ σ'.ch.S σ'.ch.B σ'.ch.loc (Ds : Set Ω) hS'h hB'D hQs g hg)
  · show σ'.U ∈ _
    rw [hU']
    exact (hDs' _).mp (Ds.sub_mem ((hDs' _).mpr hD.2) hcD)

def HasseDerivBoundAtSimpleRoot : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) (f : Polynomial Ω) (c U : Ω),
    f.eval c = 0 → (derivative f).eval c ≠ 0 → (∀ z, f.eval z = 0 → z ≠ c → w (U - c) < w (c - z)) →
    ∀ j, 2 ≤ j → w ((hasseDeriv j f).eval c) * w (U - c) ^ (j - 1) < w ((derivative f).eval c)

namespace MonomialCompletionOfClosure

theorem eval_add_eq_sum_hasseDeriv {Ω : Type u} [Field Ω] (f : Polynomial Ω) (c Y : Ω) :
    f.eval (c + Y) = ∑ j ∈ Finset.range (f.natDegree + 1), (hasseDeriv j f).eval c * Y ^ j := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp [taylor_coeff]

theorem sum_range_eq_add_mul_sum_ite {Ω : Type u} [Field Ω] (N k0 : ℕ) (hk : k0 ≤ N) (a g : ℕ → Ω) (pivotCoeff B : Ω) (h0 : a k0 = pivotCoeff)
    (h1 : ∀ j, j ≠ k0 → a j = B * g j) :
    ∑ j ∈ Finset.range (N + 1), a j = pivotCoeff + B * ∑ j ∈ Finset.range (N + 1), (if j = k0 then 0 else g j) := by
  have : ∀ j, a j = (if j = k0 then pivotCoeff else 0) + B * (if j = k0 then 0 else g j) := by
    intro j
    by_cases h : j = k0
    · subst h; simp [h0]
    · simp [h, h1 j h]
  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 (by omega)), Finset.mul_sum]

theorem eval_mem_of_coeff_mem {Ω : Type u} [Field Ω] (T : Subring Ω) (f : Polynomial Ω) (hcoef : ∀ i, f.coeff i ∈ T)
    {z : Ω} (hz : z ∈ T) : f.eval z ∈ T := by
  rw [eval_eq_sum_range]
  exact T.sum_mem fun i _ => T.mul_mem (hcoef i) (T.pow_mem hz i)

theorem hasseDeriv_derivative_eval {Ω : Type u} [Field Ω] (f : Polynomial Ω) (j : ℕ) (c : Ω) :
    (hasseDeriv j (derivative f)).eval c = ((j + 1 : ℕ) : Ω) * (hasseDeriv (j + 1) f).eval c := by
  have h := LinearMap.congr_fun (hasseDeriv_comp j 1) f
  rw [LinearMap.comp_apply, hasseDeriv_one] at h
  rw [h, LinearMap.smul_apply, eval_smul, Nat.choose_succ_self_right, nsmul_eq_mul]

end MonomialCompletionOfClosure

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialCompletionOfClosure Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership in
theorem simpleRootMemMonomialFractionClosure_of_hasseDerivBound (hRB : HasseDerivBoundAtSimpleRoot.{u}) : SimpleRootMemMonomialFractionClosure.{u} p := by
  intro Ω _ _ _ w hc κ n τ d A hA U c β' f hU hcoef hfc hdf hroots hUc hβm hβw hβq hmf hNP
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hunit := regularLocalChartData_inv_mem_of_valuation_eq_one d
  obtain ⟨Ds, hDs, -⟩ := existsSubringClosure p Ω w hc κ τ d A hA
  have hDs' : ∀ z, z ∈ Ds ↔ z ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) := by
    intro z; rw [← hDs]; rfl
  have hQ := divMonomialMemClosure p Ω w hc κ τ d A hA
  let H := completionSubring w d.R.toSubring hw
  have hμR : (∏ i, ((d.x i : d.R) : Ω)) ∈ d.R.toSubring := Subring.prod_mem _ fun i _ => regularLocalChartData_boundaryCoord_mem d i
  have hμ1 : w (∏ i, ((d.x i : d.R) : Ω)) < 1 := regularLocalChartData_valuation_prod_lt_one d
  have hμ0 : (∏ i, ((d.x i : d.R) : Ω)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx0 i
  set μ := ∏ i, ((d.x i : d.R) : Ω) with hμdef
  have hμH : μ ∈ H := mem_adicCompletion_of_mem w _ hμR
  have hf1 : (derivative f).eval c ≠ 0 := hdf
  set f1 := (derivative f).eval c with hf1def
  by_cases hU0 : U - c = 0
  · have : c = U := (sub_eq_zero.mp hU0).symm
    rw [this]; exact hU
  have hβ0 : β' ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ hx0 hβm
  set u := (U - c) / β' with hu
  have huH : u ∈ H := hβq
  have hU'eq : U - c = β' * u := by rw [hu]; field_simp
  have hU'H : U - c ∈ H := hUc
  have hq : ∀ j, 2 ≤ j → (β' ^ (j - 1) * (hasseDeriv j f).eval c) / f1 / μ ∈ H := by
    intro j hj
    have hlt : w (β' ^ (j - 1) * (hasseDeriv j f).eval c) < w f1 := by
      rw [map_mul, map_pow, hβw, mul_comm]; exact hRB Ω w f c U hfc hdf hroots j hj
    exact (hNP _ ⟨j, hj, rfl⟩ hdf).2 hlt
  have hN1 : 1 ≤ f.natDegree := by
    by_contra h
    apply hdf
    rw [hf1def, derivative_of_natDegree_zero (by omega)]; simp
  set G1 : ℕ → Ω := fun j => ((j + 1 : ℕ) : Ω) * ((β' ^ (j + 1 - 1) * (hasseDeriv (j + 1) f).eval c) / f1 / μ) * u ^ j
    with hG1
  set S1 := ∑ j ∈ Finset.range ((derivative f).natDegree + 1), (if j = 0 then 0 else G1 j) with hS1
  have hS1H : S1 ∈ H := by
    refine H.sum_mem fun j _ => ?_
    split_ifs with hj
    · exact H.zero_mem
    · exact H.mul_mem (H.mul_mem (natCast_mem H _) (hq (j + 1) (by omega))) (H.pow_mem huH j)
  have hs : (derivative f).eval U = f1 * (1 + μ * S1) := by
    have e1 := eval_add_eq_sum_hasseDeriv (derivative f) c (U - c)
    rw [add_sub_cancel] at e1
    rw [e1, sum_range_eq_add_mul_sum_ite _ 0 (Nat.zero_le _) _ G1 f1 (f1 * μ)]
    · ring
    · simp [f1]
    · intro j hj
      rw [hasseDeriv_derivative_eval, hG1]
      simp only
      rw [hU'eq, Nat.add_sub_cancel]
      field_simp
      ring
  obtain ⟨hinv1, hne1⟩ := inv_one_add_mul_mem_adicCompletion w _ hw hunit hS1H ⟨μ, hμR⟩ hμ1
  set s := (derivative f).eval U with hsdef
  have hsD : s ∈ Ds := by
    refine eval_mem_of_coeff_mem Ds _ (fun i => ?_) ((hDs' _).mpr hU)
    rw [coeff_derivative]
    exact Ds.mul_mem ((hDs' _).mpr (hcoef _)) (Ds.add_mem (natCast_mem Ds _) Ds.one_mem)
  have hsM : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) s := by
    rw [hs, mul_comm]
    exact isMonomialInCompletion_unit_mul w _ hw _ hmf (H.add_mem H.one_mem (H.mul_mem hμH hS1H)) hne1 hinv1
  let Z : ℕ → Ω := fun k => Nat.rec U (fun _ z => z - f.eval z / s) k
  have hZs : ∀ k, Z (k + 1) = Z k - f.eval (Z k) / s := fun k => rfl
  have hstep : ∀ k, (Z k ∈ Ds ∧ ∃ h ∈ H, Z k - c = (U - c) * μ ^ k * h) := by
    intro k
    induction k with
    | zero => exact ⟨(hDs' _).mpr hU, 1, H.one_mem, by simp [Z]⟩
    | succ k ih =>
      obtain ⟨hZD, h, hH, he⟩ := ih
      have hY' : Z k - c = β' * u * μ ^ k * h := by rw [he, hU'eq]
      have hZc : Z k = c + (Z k - c) := by ring
      set G2 : ℕ → Ω := fun j => if 2 ≤ j then
        ((β' ^ (j - 1) * (hasseDeriv j f).eval c) / f1 / μ) * (u * μ ^ k * h) ^ (j - 1) else 0 with hG2
      set S2 := ∑ j ∈ Finset.range (f.natDegree + 1), (if j = 1 then 0 else G2 j) with hS2
      have hS2H : S2 ∈ H := by
        refine H.sum_mem fun j _ => ?_
        simp only [hG2]
        split_ifs with h1 h2
        · exact H.zero_mem
        · exact H.mul_mem (hq j h2) (H.pow_mem (H.mul_mem (H.mul_mem huH (H.pow_mem hμH k)) hH) _)
        · exact H.zero_mem
      have hfZ : f.eval (Z k) = f1 * (Z k - c) * (1 + μ * S2) := by
        have e1 := eval_add_eq_sum_hasseDeriv f c (Z k - c)
        rw [← hZc] at e1
        rw [e1, sum_range_eq_add_mul_sum_ite _ 1 hN1 _ G2 (f1 * (Z k - c)) (f1 * (Z k - c) * μ)]
        · ring
        · simp [hf1def]
        · intro j hj
          simp only [hG2]
          split_ifs with h2
          · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
            rw [show m + 2 - 1 = m + 1 by omega]
            rw [hY']
            field_simp
            ring
          · have : j = 0 := by omega
            subst this
            simp [hfc]
      have hq1 : f.eval (Z k) / s = (Z k - c) * (1 + μ * S2) * (1 + μ * S1)⁻¹ := by
        rw [hfZ, hs]; field_simp
      refine ⟨?_, h * (S1 - S2) * (1 + μ * S1)⁻¹,
        H.mul_mem (H.mul_mem hH (H.sub_mem hS1H hS2H)) hinv1, ?_⟩
      · rw [hZs]
        refine Ds.sub_mem hZD ((hDs' _).mpr (hQ _ _ ((hDs' _).mp (eval_mem_of_coeff_mem Ds f (fun i => (hDs' _).mpr (hcoef i))
          hZD)) ((hDs' _).mp hsD) hsM ?_))
        rw [hq1, he]
        exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hU'H (H.pow_mem hμH k)) hH)
          (H.add_mem H.one_mem (H.mul_mem hμH hS2H))) hinv1
      · rw [hZs, sub_right_comm, hq1, he]
        field_simp
        ring
  have hcH : c ∈ adicCompletion w d.R.toSubring := by
    have : c = U - (U - c) := by ring
    rw [this]; exact H.sub_mem hU.1 hU'H
  refine closureIsAdicallyClosed p Ω w hc κ τ d A hA c Z hcH (fun k => (hDs' _).mp (hstep k).1) (fun k => ?_)
  obtain ⟨h, hH, he⟩ := (hstep k).2
  have : (c - Z k) / μ ^ k = -((U - c) * h) := by
    rw [show c - Z k = -(Z k - c) by ring, he]; field_simp
  rw [this]; exact H.neg_mem (H.mul_mem hU'H hH)

namespace MonomialCompletionOfClosure

theorem prod_X_sub_C_valuation_coeff_mul_pow_lt_coeff_zero {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (r : ℝ≥0) (s : Multiset Ω)
    (hs : ∀ a ∈ s, r < w a) :
    ((s.map fun a => X - C a).prod).coeff 0 ≠ 0 ∧
      ∀ i, 1 ≤ i → w (((s.map fun a => X - C a).prod).coeff i) * r ^ i < w (((s.map fun a => X - C a).prod).coeff 0) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun i hi => ?_⟩
    simp [coeff_one, show i ≠ 0 by omega]
  | cons a s ih =>
    have ha : r < w a := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, hi⟩ := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
    set q := (s.map fun a => X - C a).prod with hqdef
    have hwa : 0 < w a := lt_of_le_of_lt (by positivity) ha
    have ha0 : a ≠ 0 := fun h => by rw [h, map_zero] at hwa; exact lt_irrefl _ hwa
    have hc0 : (q * (X - C a)).coeff 0 = q.coeff 0 * -a := by rw [mul_coeff_zero]; simp
    refine ⟨by rw [hc0]; exact mul_ne_zero h0 (neg_ne_zero.mpr ha0), ?_⟩
    intro i hi1
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hq0 : 0 < w (q.coeff 0) := (Valuation.pos_iff w).2 h0
    rw [coeff_mul_X_sub_C, hc0, map_mul, Valuation.map_neg]
    have hA : w (q.coeff k) * r ^ (k + 1) < w (q.coeff 0) * w a := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; rw [zero_add, pow_one]; exact mul_lt_mul_of_pos_left ha hq0
      · calc w (q.coeff k) * r ^ (k + 1) = (w (q.coeff k) * r ^ k) * r := by ring
          _ ≤ w (q.coeff 0) * r := mul_le_mul_of_nonneg_right (hi k hk).le (by positivity)
          _ < w (q.coeff 0) * w a := mul_lt_mul_of_pos_left ha hq0
    have hB : w (q.coeff (k + 1) * a) * r ^ (k + 1) < w (q.coeff 0) * w a := by
      rw [map_mul]
      calc w (q.coeff (k + 1)) * w a * r ^ (k + 1) = w a * (w (q.coeff (k + 1)) * r ^ (k + 1)) := by ring
        _ < w a * w (q.coeff 0) := mul_lt_mul_of_pos_left (hi (k + 1) (by omega)) hwa
        _ = w (q.coeff 0) * w a := mul_comm _ _
    calc w (q.coeff k - q.coeff (k + 1) * a) * r ^ (k + 1)
        ≤ max (w (q.coeff k)) (w (q.coeff (k + 1) * a)) * r ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (Valuation.map_sub w _ _) (by positivity)
      _ < w (q.coeff 0) * w a := by
          rw [max_mul_of_nonneg _ _ (by positivity)]; exact max_lt hA hB

end MonomialCompletionOfClosure

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialCompletionOfClosure in
theorem hasseDerivBoundAtSimpleRoot : HasseDerivBoundAtSimpleRoot.{u} := by
  intro Ω _ _ w f c U hfc hdf hroots j hj
  have hg0 : (taylor c f).coeff 0 = 0 := by rw [taylor_coeff_zero]; exact hfc
  obtain ⟨h, hgh⟩ := X_dvd_iff.mpr hg0
  have hcoef : ∀ i, h.coeff i = (hasseDeriv (i + 1) f).eval c := by
    intro i; rw [← taylor_coeff, hgh, coeff_X_mul]
  have h0 : h.coeff 0 = (derivative f).eval c := by rw [hcoef]; simp
  have hne : h ≠ 0 := fun hh => hdf (by rw [← h0, hh, coeff_zero])
  have hroot : ∀ ρ ∈ h.roots, w (U - c) < w ρ := by
    intro ρ hρ
    have hρ0 : h.eval ρ = 0 := (mem_roots hne).mp hρ
    have hρne : ρ ≠ 0 := by
      intro h'
      rw [h', ← coeff_zero_eq_eval_zero, h0] at hρ0
      exact hdf hρ0
    have hf0 : f.eval (ρ + c) = 0 := by
      rw [← taylor_eval, hgh, eval_mul, eval_X, hρ0, mul_zero]
    have := hroots (ρ + c) hf0 (fun h' => hρne (by linear_combination h'))
    rwa [show c - (ρ + c) = -ρ by ring, Valuation.map_neg] at this
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := h))
  obtain ⟨_, hb⟩ := prod_X_sub_C_valuation_coeff_mul_pow_lt_coeff_zero w (w (U - c)) h.roots hroot
  have hcoefq : ∀ i, h.coeff i = h.leadingCoeff * ((h.roots.map fun a => X - C a).prod).coeff i := by
    intro i
    conv_lhs => rw [← hfac]
    rw [coeff_C_mul]
  have hlc : 0 < w h.leadingCoeff := (Valuation.pos_iff w).2 (leadingCoeff_ne_zero.mpr hne)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  rw [show i + 2 - 1 = i + 1 by omega, ← hcoef (i + 1), ← h0, hcoefq, hcoefq 0, map_mul, map_mul, mul_assoc]
  exact mul_lt_mul_of_pos_left (hb (i + 1) (by omega)) hlc

theorem chartedClosureStableUnderStepKind_isRecentreStepFull : ChartedClosureStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRecentreStepFull p w σ σ' rc) :=
  chartedClosureStableUnderStepKind_of_simpleRootMem (simpleRootMemMonomialFractionClosure_of_hasseDerivBound hasseDerivBoundAtSimpleRoot)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
