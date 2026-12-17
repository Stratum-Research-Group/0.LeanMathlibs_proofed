import Desingularization.WeakFactorization.StarSubdivision.StratumIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra k K} (hab : _root_.Desingularization.LogRegularModels.Dominates a b) (hbc : _root_.Desingularization.LogRegularModels.Dominates b c) : _root_.Desingularization.LogRegularModels.Dominates a c := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at *
  exact ⟨hbc.1.trans hab.1, hbc.2.trans hab.2⟩

theorem span_span_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : _root_.Desingularization.LogRegularModels.spanIn S (_root_.Desingularization.LogRegularModels.spanIn R T) = _root_.Desingularization.LogRegularModels.spanIn S T := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    have hy' : y ∈ Submodule.span R T := hy
    refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span S T) ?_ ?_ ?_ ?_ hy'
    · intro z hz
      exact Submodule.subset_span hz
    · exact zero_mem _
    · intro a c _ _ ha hc
      exact add_mem ha hc
    · intro r z _ hz
      have e : r • z = (⟨r, h r.2⟩ : S) • z := rfl
      rw [e]
      exact Submodule.smul_mem _ _ hz
  · exact Submodule.span_mono Submodule.subset_span

private theorem rc_zero' {m : ℕ} (s : Finset (Fin m → ℤ)) : (0 : Fin m → ℚ) ∈ rationalCone s := by
  unfold rationalCone
  exact ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

private theorem rc_add' {m : ℕ} {s : Finset (Fin m → ℤ)} {x y : Fin m → ℚ} (hx : x ∈ rationalCone s)
    (hy : y ∈ rationalCone s) : x + y ∈ rationalCone s := by
  unfold rationalCone at *
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨c + d, fun v => add_nonneg (hc v) (hd v), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem rc_smul' {m : ℕ} {s : Finset (Fin m → ℤ)} {x : Fin m → ℚ} {q : ℚ} (hq : 0 ≤ q)
    (hx : x ∈ rationalCone s) : q • x ∈ rationalCone s := by
  unfold rationalCone at *
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun v => q * c v, fun v => mul_nonneg hq (hc v), ?_⟩
  simp only [Finset.smul_sum, mul_smul]

private theorem rc_sum' {m : ℕ} {s : Finset (Fin m → ℤ)} {ι : Type*} (t : Finset ι) (f : ι → Fin m → ℚ)
    (h : ∀ i ∈ t, f i ∈ rationalCone s) : ∑ i ∈ t, f i ∈ rationalCone s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using rc_zero' s
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact rc_add' (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem rc_gen' {m : ℕ} {s : Finset (Fin m → ℤ)} {w : Fin m → ℤ} (hw : w ∈ s) :
    (fun i => ((w i : ℤ) : ℚ)) ∈ rationalCone s := by
  classical
  unfold rationalCone
  refine ⟨fun v => if v = w then 1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' s w, if_pos hw]

private theorem rc_coneAt_coord' {m : ℕ} (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) {y : Fin m → ℚ}
    (hy : y ∈ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R)) (i : Fin m) :
    0 ≤ y i ∧ (¬ R ≤ ξ i → y i = 0) := by
  classical
  unfold rationalCone at hy
  obtain ⟨c, hc, rfl⟩ := hy
  unfold _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · refine Finset.sum_nonneg fun w hw => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    refine mul_nonneg (hc _) ?_
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  · intro hi
    refine Finset.sum_eq_zero fun w hw => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    have hj' : R ≤ ξ j := by simpa using hj
    have hij : i ≠ j := by
      rintro rfl
      exact hi hj'
    simp [Pi.single_apply, hij]

theorem cone_subset_localCone_of_generators {m : ℕ} (ξ : Fin m → Subalgebra k K) (R : Subalgebra k K) {σ : Finset (Fin m → ℤ)}
    (h : ∀ v ∈ σ, ∀ i, 0 ≤ v i ∧ (¬ R ≤ ξ i → v i = 0)) : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R) := by
  classical
  intro y hy
  unfold rationalCone at hy
  obtain ⟨c, hc, rfl⟩ := hy
  refine rc_sum' _ _ fun v hv => rc_smul' (hc v) ?_
  have hdec : (fun i => ((v i : ℤ) : ℚ)) =
      ∑ j, ((v j : ℤ) : ℚ) • (fun i => (((Pi.single j (1 : ℤ) : Fin m → ℤ) i : ℤ) : ℚ)) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdec]
  refine rc_sum' _ _ fun j _ => ?_
  by_cases hj : R ≤ ξ j
  · refine rc_smul' (by exact_mod_cast (h v hv j).1) (rc_gen' ?_)
    unfold _root_.Desingularization.WeakFactorization.ToroidalFans.coneAt
    exact Finset.mem_image.2 ⟨j, by simpa using hj, rfl⟩
  · rw [(h v hv j).2 hj]
    simpa using rc_zero' _

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K}

theorem generator_nonneg {Δ₀ Δ : RegularFan m} (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀) (hr : Δ.IsRefinement Δ₀) {σ : Finset (Fin m → ℤ)}
    (hσ : σ ∈ Δ.cones) {v : Fin m → ℤ} (hv : v ∈ σ) (i : Fin m) : 0 ≤ v i := by
  unfold _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf at hF
  unfold RegularFan.IsRefinement at hr
  obtain ⟨σ₀, hσ₀, hsub⟩ := hr.2 σ hσ
  obtain ⟨R, -, rfl⟩ := (hF σ₀).1 hσ₀
  have h := (rc_coneAt_coord' ξ R (hsub (rc_gen' hv)) i).1
  exact_mod_cast h

private theorem mem_loc_exists_mul' {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {y : K}
    (hy : y ∈ _root_.Desingularization.LogRegularModels.localizationAt A q) :
    ∃ c : A, c ∉ q ∧ (c : K) * y ∈ A := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | ⟨b, hb, rfl⟩
    · exact ⟨1, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h), by simpa using hz⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : K) ≠ 0 := by
        intro h0
        apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]
        exact q.zero_mem
      rw [mul_inv_cancel₀ hb0]
      exact A.one_mem
  | algebraMap r =>
    exact ⟨1, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h), by simpa using A.algebraMap_mem r⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, hc, hcy⟩ := hy
    obtain ⟨d, hd, hdz⟩ := hz
    refine ⟨c * d, fun h => (hq.mem_or_mem h).elim hc hd, ?_⟩
    have e : ((c * d : A) : K) * (y + z) = (d : K) * ((c : K) * y) + (c : K) * ((d : K) * z) := by
      push_cast
      ring
    rw [e]
    exact A.add_mem (A.mul_mem d.2 hcy) (A.mul_mem c.2 hdz)
  | mul y z _ _ hy hz =>
    obtain ⟨c, hc, hcy⟩ := hy
    obtain ⟨d, hd, hdz⟩ := hz
    refine ⟨c * d, fun h => (hq.mem_or_mem h).elim hc hd, ?_⟩
    have e : ((c * d : A) : K) * (y * z) = ((c : K) * y) * ((d : K) * z) := by
      push_cast
      ring
    rw [e]
    exact A.mul_mem hcy hdz

private theorem isUnitIn_mul' {S : Subalgebra k K} {a b : K}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn S a) (hb : _root_.Desingularization.LogRegularModels.IsUnitIn S b) :
    _root_.Desingularization.LogRegularModels.IsUnitIn S (a * b) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨S.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact S.mul_mem ha3 hb3

theorem exists_centre_dominated {A S R₀ : Subalgebra k K} (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) (hAS : A ≤ S) (hR₀A : R₀ ≤ A)
    (hN : _root_.Desingularization.LogRegularModels.nonUnits R₀ ⊆ _root_.Desingularization.LogRegularModels.nonUnits S) : ∃ T ∈ _root_.Desingularization.LogRegularModels.spec A, _root_.Desingularization.LogRegularModels.Dominates S T ∧ _root_.Desingularization.LogRegularModels.Dominates T R₀ := by
  classical
  have hloc := hS
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra at hloc
  
  let p : Ideal A :=
    { carrier := {a | ¬ _root_.Desingularization.LogRegularModels.IsUnitIn S (a : K)}
      zero_mem' := by
        intro h
        unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h
        exact h.2.1 rfl
      add_mem' := by
        intro a c ha hc hac
        apply ha
        have hu := hac
        unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu
        obtain ⟨hu1, hu2, hu3⟩ := hu
        have haS : (a : K) ∈ S := hAS a.2
        have hcS : (c : K) ∈ S := hAS c.2
        have hx : (a : K) * ((a + c : A) : K)⁻¹ ∈ S := S.mul_mem haS hu3
        have hsum : 1 - (a : K) * ((a + c : A) : K)⁻¹ = (c : K) * ((a + c : A) : K)⁻¹ := by
          field_simp
          push_cast
          ring
        have hinv : _root_.Desingularization.LogRegularModels.IsUnitIn S ((a + c : A) : K) := hac
        rcases hloc _ hx with h1 | h1
        · have := isUnitIn_mul' h1 hinv
          rwa [mul_assoc, inv_mul_cancel₀ hu2, mul_one] at this
        · rw [hsum] at h1
          have := isUnitIn_mul' h1 hinv
          rw [mul_assoc, inv_mul_cancel₀ hu2, mul_one] at this
          exact absurd this hc
      smul_mem' := by
        intro c a ha hca
        apply ha
        have hu := hca
        unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu ⊢
        obtain ⟨hu1, hu2, hu3⟩ := hu
        have e : ((c • a : A) : K) = (c : K) * (a : K) := rfl
        rw [e] at hu2 hu3
        refine ⟨hAS a.2, right_ne_zero_of_mul hu2, ?_⟩
        have : (a : K)⁻¹ = (c : K) * ((c : K) * (a : K))⁻¹ := by
          have hc0 : (c : K) ≠ 0 := left_ne_zero_of_mul hu2
          field_simp
        rw [this]
        exact S.mul_mem (hAS c.2) hu3 }
  have hp : p.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : A) ∈ p := by rw [htop]; exact Submodule.mem_top
      apply h1
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn
      exact ⟨S.one_mem, one_ne_zero, by simpa using S.one_mem⟩
    · intro a c hac
      by_contra hn
      obtain ⟨ha, hc⟩ := not_or.1 hn
      have ha' : _root_.Desingularization.LogRegularModels.IsUnitIn S (a : K) := by
        by_contra h; exact ha h
      have hc' : _root_.Desingularization.LogRegularModels.IsUnitIn S (c : K) := by
        by_contra h; exact hc h
      exact hac (isUnitIn_mul' ha' hc')
  have hmemp : ∀ a : A, a ∉ p ↔ _root_.Desingularization.LogRegularModels.IsUnitIn S (a : K) := by
    intro a
    change ¬ ¬ _ ↔ _
    exact not_not
  set T := _root_.Desingularization.LogRegularModels.localizationAt A p with hTdef
  have hAT : A ≤ T := fun y hy => by
    rw [hTdef]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hy)
  have hinvT : ∀ b : A, b ∉ p → (b : K)⁻¹ ∈ T := fun b hb => by
    rw [hTdef]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hTS : T ≤ S := by
    rw [hTdef]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨b, hb, rfl⟩)
    · exact hAS hy
    · have := (hmemp b).1 hb
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn at this
      exact this.2.2
  refine ⟨T, ⟨p, hp, rfl⟩, ?_, ?_⟩
  · unfold _root_.Desingularization.LogRegularModels.Dominates
    refine ⟨hTS, ?_⟩
    intro f hf
    unfold _root_.Desingularization.LogRegularModels.nonUnits at hf ⊢
    obtain ⟨hfT, hfu⟩ := hf
    refine ⟨hTS hfT, fun hfS => hfu ?_⟩
    obtain ⟨c, hc, hcf⟩ := mem_loc_exists_mul' hp hfT
    have hcu : _root_.Desingularization.LogRegularModels.IsUnitIn S ((c : K) * f) :=
      isUnitIn_mul' ((hmemp c).1 hc) hfS
    have hcf' : (⟨(c : K) * f, hcf⟩ : A) ∉ p := (hmemp _).2 hcu
    have hinv := hinvT _ hcf'
    have hf0 : f ≠ 0 := by
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hfS
      exact hfS.2.1
    have hc0 : (c : K) ≠ 0 := by
      unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hcu
      exact left_ne_zero_of_mul hcu.2.1
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn
    refine ⟨hfT, hf0, ?_⟩
    have e : f⁻¹ = (c : K) * ((c : K) * f)⁻¹ := by
      field_simp
    rw [e]
    exact T.mul_mem (hAT c.2) hinv
  · unfold _root_.Desingularization.LogRegularModels.Dominates
    refine ⟨hR₀A.trans hAT, ?_⟩
    intro f hf
    have hfS := hN hf
    unfold _root_.Desingularization.LogRegularModels.nonUnits at hf hfS ⊢
    refine ⟨hAT (hR₀A hf.1), fun hu => hfS.2 ?_⟩
    unfold _root_.Desingularization.LogRegularModels.IsUnitIn at hu ⊢
    exact ⟨hfS.1, hu.2.1, hTS hu.2.2⟩

theorem erase_union_of_mem {σ τ : Finset (Fin m → ℤ)} (hτσ : τ ⊆ σ) {ρ₀ : Fin m → ℤ} (hρ₀ : ρ₀ ∈ τ) :
    σ.erase ρ₀ ∪ τ = σ := by
  ext y
  simp only [Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact h
    · exact hτσ h
  · intro h
    by_cases hy : y = ρ₀
    · subst hy
      exact Or.inr hρ₀
    · exact Or.inl ⟨hy, h⟩

private theorem pairing_sum_right' {m : ℕ} {ι : Type*} (a : Fin m → ℤ) (t : Finset ι) (f : ι → Fin m → ℤ) :
    pairing a (∑ j ∈ t, f j) = ∑ j ∈ t, pairing a (f j) := by
  unfold pairing
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem pairing_dual_single' {b : Module.Basis (Fin m) ℤ (Fin m → ℤ)} {σ : Finset (Fin m → ℤ)}
    (hb : (σ : Set (Fin m → ℤ)) ⊆ Set.range b) {ρ v : Fin m → ℤ} (hρ : ρ ∈ σ) (hv : v ∈ σ) :
    pairing (dualVectorOf b ρ) v = if v = ρ then 1 else 0 := by
  classical
  have h := pairing_sum_dualVectorOf (T := {ρ}) hb (Finset.singleton_subset_iff.2 hρ) hv
  simpa using h

private theorem pairing_sub_left' (a c v : Fin m → ℤ) : pairing (a - c) v = pairing a v - pairing c v := by
  unfold pairing
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem pairing_add_left' (a c v : Fin m → ℤ) : pairing (a + c) v = pairing a v + pairing c v := by
  unfold pairing
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem pairing_nsmul_left' (n : ℕ) (a v : Fin m → ℤ) : pairing (n • a) v = (n : ℤ) * pairing a v := by
  unfold pairing
  simp only [Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem pairing_sum_left' {ι : Type*} (t : Finset ι) (f : ι → Fin m → ℤ) (v : Fin m → ℤ) :
    pairing (∑ j ∈ t, f j) v = ∑ j ∈ t, pairing (f j) v := by
  unfold pairing
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem laurent_nsmul_mem' {S : Subalgebra k K} (x : Fin m → Kˣ) (g : Fin m → ℤ)
    (hg : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x g ∈ S) (n : ℕ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (n • g) ∈ S := by
  induction n with
  | zero =>
    have e : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x ((0 : ℕ) • g) = 1 := by
      unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
      simp
    rw [e]
    exact S.one_mem
  | succ n ih =>
    rw [succ_nsmul, LogCharts.TaylorMaps.laurentMonomial_add]
    exact S.mul_mem ih hg

private theorem laurent_sum_mem' {S : Subalgebra k K} (x : Fin m → Kˣ) {ι : Type*} (t : Finset ι) (f : ι → Fin m → ℤ)
    (h : ∀ j ∈ t, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (f j) ∈ S) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (∑ j ∈ t, f j) ∈ S := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have e : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (∑ j ∈ (∅ : Finset ι), f j) = 1 := by
      unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
      simp
    rw [e]
    exact S.one_mem
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, LogCharts.TaylorMaps.laurentMonomial_add]
    exact S.mul_mem (h a (Finset.mem_insert_self a t)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem star_subdivision_point {Δ₀ Δ₁ Δ₂ : RegularFan m} (hF : _root_.Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀) (hr : Δ₁.IsRefinement Δ₀)
    {τ : Finset (Fin m → ℤ)} (hst : Δ₂.IsStarSubdivision Δ₁ τ) (hS : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X)
    {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ Δ₁.cones) (hsub : rationalCone σ ⊆ rationalCone (_root_.Desingularization.WeakFactorization.ToroidalFans.coneAt ξ R₀)) {x : Fin m → Kˣ}
    (hx : DivisorCoordinates X D ξ R₀ x) {b : Module.Basis (Fin m) ℤ (Fin m → ℤ)} (hb : (σ : Set (Fin m → ℤ)) ⊆ Set.range b)
    (hτσ : τ ⊆ σ) {ρ₀ : Fin m → ℤ} (hρ₀ : ρ₀ ∈ τ) {Rs : Subalgebra k K} (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra Rs) (hR₀s : R₀ ≤ Rs)
    (hN : _root_.Desingularization.LogRegularModels.nonUnits R₀ ⊆ _root_.Desingularization.LogRegularModels.nonUnits Rs) (hA : ∀ χ, (∀ v ∈ σ, 0 ≤ pairing χ v) → Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ∈ Rs)
    (hq : ∀ ρ ∈ τ, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x (dualVectorOf b ρ - dualVectorOf b ρ₀) ∈ Rs) :
    ∃ T ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₂, _root_.Desingularization.LogRegularModels.Dominates Rs T := by
  classical
  set s : Fin m → ℤ := ∑ v ∈ τ, v with hs
  set σ' : Finset (Fin m → ℤ) := insert s (σ.erase ρ₀) with hσ'
  
  have hst' := hst
  unfold RegularFan.IsStarSubdivision at hst'
  have hface : σ.erase ρ₀ ∈ Δ₁.cones := Δ₁.2 σ hσ _ (Finset.erase_subset _ _)
  have hnot : ¬ τ ⊆ σ.erase ρ₀ := by
    intro h
    have := h hρ₀
    simp at this
  have hσ'mem : σ' ∈ Δ₂.cones := by
    refine (hst'.2.2 σ').2 (Or.inr ⟨σ.erase ρ₀, hface, hnot, ?_, rfl⟩)
    rw [erase_union_of_mem hτσ hρ₀]
    exact hσ
  
  have hcoord : ∀ v ∈ σ, ∀ i, 0 ≤ v i ∧ (¬ R₀ ≤ ξ i → v i = 0) := by
    intro v hv i
    have h := rc_coneAt_coord' ξ R₀ (hsub (rc_gen' hv)) i
    refine ⟨by exact_mod_cast h.1, fun hi => by exact_mod_cast h.2 hi⟩
  have hgen : ∀ v ∈ σ', ∀ i, 0 ≤ v i ∧ (¬ R₀ ≤ ξ i → v i = 0) := by
    intro v hv i
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [hs, Finset.sum_apply]
      refine ⟨Finset.sum_nonneg fun w hw => (hcoord w (hτσ hw) i).1, fun hi => ?_⟩
      exact Finset.sum_eq_zero fun w hw => (hcoord w (hτσ hw) i).2 hi
    · exact hcoord v (Finset.mem_of_mem_erase hv) i
  have hσ'c := cone_subset_localCone_of_generators ξ R₀ hgen
  
  have key : ∀ χ : Fin m → ℤ, (∀ v ∈ σ', 0 ≤ pairing χ v) →
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x χ ∈ Rs := by
    intro χ hχ
    set t := τ.erase ρ₀ with ht
    let n : (Fin m → ℤ) → ℕ := fun ρ => (pairing χ ρ).toNat
    let δ : (Fin m → ℤ) → Fin m → ℤ := fun ρ => dualVectorOf b ρ - dualVectorOf b ρ₀
    set ψ : Fin m → ℤ := χ - ∑ ρ ∈ t, n ρ • δ ρ with hψ
    have hnt : ∀ ρ ∈ t, (n ρ : ℤ) = pairing χ ρ := by
      intro ρ hρ
      have hρ' : ρ ∈ σ' := Finset.mem_insert_of_mem
        (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hρ).1, hτσ (Finset.mem_of_mem_erase hρ)⟩)
      exact Int.toNat_of_nonneg (hχ ρ hρ')
    have hψσ : ∀ v ∈ σ, 0 ≤ pairing ψ v := by
      intro v hv
      have hδ : ∀ ρ ∈ t, pairing (δ ρ) v = (if v = ρ then 1 else 0) - (if v = ρ₀ then 1 else 0) := by
        intro ρ hρ
        simp only [δ]
        rw [pairing_sub_left', pairing_dual_single' hb (hτσ (Finset.mem_of_mem_erase hρ)) hv,
          pairing_dual_single' hb (hτσ hρ₀) hv]
      have hsum : pairing (∑ ρ ∈ t, n ρ • δ ρ) v
          = ∑ ρ ∈ t, (n ρ : ℤ) * ((if v = ρ then 1 else 0) - (if v = ρ₀ then 1 else 0)) := by
        rw [pairing_sum_left']
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        rw [pairing_nsmul_left', hδ ρ hρ]
      rw [hψ, pairing_sub_left', hsum]
      by_cases hv0 : v = ρ₀
      · subst hv0
        have hvt : v ∉ t := by simp [ht]
        have e1 : ∑ ρ ∈ t, (n ρ : ℤ) * ((if v = ρ then 1 else 0) - (if v = v then 1 else 0))
            = - ∑ ρ ∈ t, pairing χ ρ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          have hne : v ≠ ρ := fun h => hvt (h ▸ hρ)
          rw [if_neg hne, if_pos rfl, hnt ρ hρ]
          ring
        rw [e1, sub_neg_eq_add]
        have hsσ : s ∈ σ' := Finset.mem_insert_self _ _
        have h := hχ s hsσ
        rw [hs, pairing_sum_right', ← Finset.add_sum_erase τ _ hρ₀] at h
        exact h
      · by_cases hvt : v ∈ t
        · have e1 : ∑ ρ ∈ t, (n ρ : ℤ) * ((if v = ρ then 1 else 0) - (if v = ρ₀ then 1 else 0))
              = pairing χ v := by
            simp only [if_neg hv0, sub_zero, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq t v, if_pos hvt, hnt v hvt]
          rw [e1, sub_self]
        · have e1 : ∑ ρ ∈ t, (n ρ : ℤ) * ((if v = ρ then 1 else 0) - (if v = ρ₀ then 1 else 0)) = 0 := by
            refine Finset.sum_eq_zero fun ρ hρ => ?_
            have hne : v ≠ ρ := fun h => hvt (h ▸ hρ)
            rw [if_neg hne, if_neg hv0]
            ring
          rw [e1, sub_zero]
          exact hχ v (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hv0, hv⟩))
    have hχeq : χ = ψ + ∑ ρ ∈ t, n ρ • δ ρ := by
      rw [hψ, sub_add_cancel]
    rw [hχeq, LogCharts.TaylorMaps.laurentMonomial_add]
    refine Rs.mul_mem (hA ψ hψσ) (laurent_sum_mem' x t _ fun ρ hρ => laurent_nsmul_mem' x _ ?_ _)
    exact hq ρ (Finset.mem_of_mem_erase hρ)
  set A := Algebra.adjoin k ((R₀ : Set K) ∪ _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R₀ σ') with hAdef
  have hAR : A ≤ Rs := (adjoin_dual_monomials_le_iff hS hR₀ hx hσ'c Rs).2 ⟨hR₀s, key⟩
  have hR₀A : R₀ ≤ A := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  obtain ⟨T, hT, h1, h2⟩ := exists_centre_dominated hloc hAR hR₀A hN
  exact ⟨T, ChartWitness.mem_toricModel ⟨hR₀, hσ'mem, hσ'c, hT, h2⟩, h1⟩

theorem pairing_dualVectorOf_sum {b : Module.Basis (Fin m) ℤ (Fin m → ℤ)} {σ τ : Finset (Fin m → ℤ)}
    (hb : (σ : Set (Fin m → ℤ)) ⊆ Set.range b) (hτσ : τ ⊆ σ) {ρ : Fin m → ℤ} (hρ : ρ ∈ σ) :
    pairing (dualVectorOf b ρ) (∑ v ∈ τ, v) = if ρ ∈ τ then 1 else 0 := by
  classical
  rw [pairing_sum_right']
  rw [Finset.sum_congr rfl fun v hv => pairing_dual_single' hb hρ (hτσ hv)]
  rw [Finset.sum_ite_eq' τ ρ]

end
end Desingularization.WeakFactorization.StarSubdivision
