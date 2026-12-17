import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.RegularPointGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes IsLocalRing

private theorem exists_finset_forall_mem_closure_pow_mul (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k] :
    ∃ B : Finset k, ∀ l : k, l ∈ AddSubmonoid.closure {x | ∃ μ : k, ∃ b ∈ B, x = μ ^ p * b} := by
  have h := Desingularization.LogResolution.FrobeniusFinite.finite_frobenius_of_charP k p
  letI M : Module k k := (frobenius k p).toAlgebra.toModule
  have h' : @Module.Finite k k _ _ M := h
  obtain ⟨B, hB⟩ := h'.fg_top
  refine ⟨B, fun l => ?_⟩
  have hl : l ∈ (⊤ : Submodule k k) := trivial
  rw [← hB] at hl
  induction hl using Submodule.span_induction with
  | mem x hx => exact AddSubmonoid.subset_closure ⟨1, x, hx, by simp⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    change (frobenius k p a) * x ∈ _
    rw [frobenius_def]
    refine AddSubmonoid.closure_induction
      (motive := fun y _ => a ^ p * y ∈ AddSubmonoid.closure {x | ∃ μ : k, ∃ b ∈ B, x = μ ^ p * b}) ?_ ?_ ?_ hx
    · rintro y ⟨μ, b, hb, rfl⟩
      exact AddSubmonoid.subset_closure ⟨a * μ, b, hb, by ring⟩
    · simp
    · intro y z _ _ hy hz; rw [mul_add]; exact add_mem hy hz

private theorem finite_of_isIntegral_of_forall_mem_closure_range_union {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (T : Finset B)
    (hT : ∀ x, x ∈ Subring.closure (Set.range f ∪ (T : Set B))) (hi : f.IsIntegral) : f.Finite := by
  refine RingHom.IsIntegral.to_finite hi ?_
  let _ := f.toAlgebra
  refine ⟨⟨T, eq_top_iff.2 fun x _ => ?_⟩⟩
  rw [← Subalgebra.mem_toSubring, Algebra.adjoin_eq_ring_closure]
  exact hT x

private theorem frobenius_isIntegral (A : Type u) [CommRing A] (p : ℕ) [Fact p.Prime] [ExpChar A p] :
    (frobenius A p).IsIntegral := by
  intro x
  refine ⟨Polynomial.X ^ p - Polynomial.C x, Polynomial.monic_X_pow_sub_C x (Fact.out : p.Prime).ne_zero, ?_⟩
  simp [frobenius_def]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem mem_closure_of_mem_adjoin {s : Set K} {Z : Subring K} (h1 : ∀ l : k, algebraMap k K l ∈ Z)
    (h2 : s ⊆ Z) {x : K} (hx : x ∈ Algebra.adjoin k s) : x ∈ Z := by
  rw [← Subalgebra.mem_toSubring, Algebra.adjoin_eq_ring_closure] at hx
  refine (Subring.closure_le.2 ?_) hx
  rintro y (⟨l, rfl⟩ | hy)
  · exact h1 l
  · exact h2 hy

private theorem mem_closure_pow_union_of_eq_localizationAt (p : ℕ) [Fact p.Prime] (R A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime)
    (hR : R = Desingularization.LogRegularModels.localizationAt A P) (t : Finset K) (ht : Algebra.adjoin k (t : Set K) = A) (B : Finset k)
    (hB : ∀ l : k, l ∈ AddSubmonoid.closure {x | ∃ μ : k, ∃ b ∈ B, x = μ ^ p * b}) :
    ∀ x ∈ R, x ∈ Subring.closure ({y | ∃ a ∈ R, y = a ^ p} ∪ (algebraMap k K '' (B : Set k)) ∪ (t : Set K)) := by
  set Z := Subring.closure ({y | ∃ a ∈ R, y = a ^ p} ∪ (algebraMap k K '' (B : Set k)) ∪ (t : Set K))
  have hk : ∀ l : k, algebraMap k K l ∈ Z := by
    intro l
    refine AddSubmonoid.closure_induction (motive := fun y _ => algebraMap k K y ∈ Z) ?_ ?_ ?_ (hB l)
    · rintro y ⟨μ, b, hb, rfl⟩
      rw [map_mul, map_pow]
      refine mul_mem (Subring.subset_closure (Or.inl (Or.inl ⟨_, R.algebraMap_mem μ, rfl⟩)))
        (Subring.subset_closure (Or.inl (Or.inr ?_)))
      exact ⟨b, hb, rfl⟩
    · simp
    · intro y z _ _ hy hz; rw [map_add]; exact add_mem hy hz
  have hA : ∀ x ∈ A, x ∈ Z := by
    intro x hx
    rw [← ht] at hx
    exact mem_closure_of_mem_adjoin hk (fun y hy => Subring.subset_closure (Or.inr hy)) hx
  have hAR : A ≤ R := by
    rw [hR]; intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
  intro x hx
  have hx' := hx
  rw [hR] at hx'
  refine mem_closure_of_mem_adjoin hk ?_ hx'
  rintro y (hy | ⟨b, hb, rfl⟩)
  · exact hA y hy
  · have hb0 : (b : K) ≠ 0 := by
      intro h0
      apply hb
      have : b = 0 := Subtype.ext h0
      rw [this]; exact P.zero_mem
    have hinv : (b : K)⁻¹ ∈ R := by rw [hR]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have e : (b : K)⁻¹ = (b : K) ^ (p - 1) * ((b : K)⁻¹) ^ p := by
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel, pow_succ, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb0), one_mul]
    rw [e]
    exact mul_mem (pow_mem (hA _ b.2) _) (Subring.subset_closure (Or.inl (Or.inl ⟨_, hinv, rfl⟩)))

theorem isFrobeniusFinite_of_isPoint (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k] (R : Subalgebra k K) (hR : IsPoint R)
    [ExpChar R p] : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p R := by
  obtain ⟨A, hA, P, hP, hRe⟩ := hR
  obtain ⟨t, ht⟩ := hA.1
  obtain ⟨B, hB⟩ := exists_finset_forall_mem_closure_pow_mul k p
  have hAR : A ≤ R := by
    rw [hRe]; intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
  let Tset : Set R := {y | (y : K) ∈ algebraMap k K '' (B : Set k) ∪ (t : Set K)}
  have hfin : Tset.Finite :=
    ((B.finite_toSet.image _).union t.finite_toSet).preimage Subtype.val_injective.injOn
  refine finite_of_isIntegral_of_forall_mem_closure_range_union (frobenius R p) hfin.toFinset ?_ (frobenius_isIntegral R p)
  intro x
  have hZ : Subring.closure ({y | ∃ a ∈ R, y = a ^ p} ∪ (algebraMap k K '' (B : Set k)) ∪ (t : Set K)) ≤
      (Subring.closure (Set.range (frobenius R p) ∪ (hfin.toFinset : Set R))).map (algebraMap R K) := by
    refine Subring.closure_le.2 ?_
    rintro y ((⟨a, ha, rfl⟩ | ⟨l, hl, rfl⟩) | hy)
    · exact ⟨frobenius R p ⟨a, ha⟩, Subring.subset_closure (Or.inl ⟨_, rfl⟩), by simp [frobenius_def]⟩
    · refine ⟨algebraMap k R l, Subring.subset_closure (Or.inr ?_), rfl⟩
      rw [Set.Finite.coe_toFinset]
      exact Or.inl ⟨l, hl, rfl⟩
    · have hyA : y ∈ A := by rw [← ht]; exact Algebra.subset_adjoin hy
      refine ⟨⟨y, hAR hyA⟩, Subring.subset_closure (Or.inr ?_), rfl⟩
      rw [Set.Finite.coe_toFinset]
      exact Or.inr hy
  have hx := hZ (mem_closure_pow_union_of_eq_localizationAt p R A P hP hRe t ht B hB x x.2)
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 hx
  have : y = x := Subtype.ext hyx
  rwa [← this]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_coe_iff (R : Subalgebra k K) (x : R) : Desingularization.LogRegularModels.IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    refine IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : R)) (Subtype.ext ?_)
    simp [mul_inv_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    refine ⟨u.1.2, ?_, ?_⟩
    · intro h
      have h1 : ((u.1 * u.2 : R) : K) = 1 := by rw [u.3]; rfl
      rw [Subalgebra.coe_mul, h, zero_mul] at h1
      exact zero_ne_one h1
    · have h1 : ((u.1 * u.2 : R) : K) = 1 := by rw [u.3]; rfl
      rw [Subalgebra.coe_mul] at h1
      rw [inv_eq_of_mul_eq_one_right h1]; exact u.2.2

theorem mem_nonUnits_iff (R : Subalgebra k K) [IsLocalRing R] (f : K) :
    f ∈ Desingularization.LogRegularModels.nonUnits R ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ maximalIdeal R := by
  constructor
  · rintro ⟨h, hu⟩
    refine ⟨h, ?_⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu'
    exact hu ((isUnitIn_coe_iff R ⟨f, h⟩).2 hu')
  · rintro ⟨h, hm⟩
    refine ⟨h, fun hu => ?_⟩
    rw [mem_maximalIdeal, mem_nonunits_iff] at hm
    exact hm ((isUnitIn_coe_iff R ⟨f, h⟩).1 hu)

theorem coe_mem_nonUnits_iff (R : Subalgebra k K) [IsLocalRing R] (x : R) :
    (x : K) ∈ Desingularization.LogRegularModels.nonUnits R ↔ x ∈ maximalIdeal R := by
  rw [mem_nonUnits_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩

theorem nonUnits_eq_spanIn_of_span_eq_maximalIdeal (R : Subalgebra k K) [IsLocalRing R] (s : Set R) (hs : Ideal.span s = maximalIdeal R) :
    Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R ((fun x : R => (x : K)) '' s) := by
  ext f
  rw [mem_nonUnits_iff, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
  have e : (fun x : R => (x : K)) '' s = (Algebra.linearMap R K) '' s := rfl
  rw [e, Submodule.span_image, Submodule.mem_map]
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨⟨f, h⟩, by rw [← hs] at hm; exact hm, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    have : x ∈ maximalIdeal R := by rw [← hs]; exact hx
    exact this

theorem isResidueFieldPBasis_of_isPBasis_residue (p : ℕ) [Fact p.Prime] (R : Subalgebra k K) [IsLocalRing R] {d : ℕ} (Wl : Fin d → R)
    (hW : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (fun i => residue R (Wl i))) :
    IsResidueFieldPBasis p R (fun i => (Wl i : K)) := by
  refine ⟨fun i => (Wl i).2, ?_, ?_⟩
  · intro f hf
    obtain ⟨a, ha, -⟩ := hW (residue R ⟨f, hf⟩)
    choose cl hcl using fun β => residue_surjective (a β)
    refine ⟨fun β => (cl β : K), fun β => (cl β).2, ?_⟩
    have e : f - ∑ β, (∏ i, (Wl i : K) ^ (β i : ℕ)) * (cl β : K) ^ p =
        ((⟨f, hf⟩ - ∑ β, (∏ i, Wl i ^ (β i : ℕ)) * cl β ^ p : R) : K) := by
      push_cast; rfl
    rw [e, coe_mem_nonUnits_iff, ← residue_eq_zero_iff, map_sub, ha, map_sum]
    simp only [map_mul, map_prod, map_pow, hcl, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
    exact sub_self _
  · intro c hc hs β
    let cl : (Fin d → Fin p) → R := fun β => ⟨c β, hc β⟩
    have e : ∑ β, (∏ i, (Wl i : K) ^ (β i : ℕ)) * c β ^ p =
        ((∑ β, (∏ i, Wl i ^ (β i : ℕ)) * cl β ^ p : R) : K) := by
      push_cast; rfl
    rw [e, coe_mem_nonUnits_iff, ← residue_eq_zero_iff, map_sum] at hs
    simp only [map_mul, map_prod, map_pow] at hs
    obtain ⟨a, -, hu⟩ := hW 0
    have h1 := hu (fun β => residue R (cl β)) (by rw [← hs]; rfl)
    have h2 := hu (fun _ => 0) (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
    have h3 : residue R (cl β) = 0 := by
      have := congrFun (h1.trans h2.symm) β
      exact this
    rw [residue_eq_zero_iff] at h3
    exact (coe_mem_nonUnits_iff R (cl β)).2 h3

theorem isPBasis_map_ringEquiv (p : ℕ) {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → A) (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (fun i => e (t i)) := by
  intro f
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), ?_, ?_⟩
  · have := congrArg e ha
    rw [RingEquiv.apply_symm_apply] at this
    rw [this]
    simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_sum, map_prod]
  · intro b hb
    have h := hu (fun I => e.symm (b I)) (by
      rw [hb]; simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, map_sum, map_prod])
    funext I
    have := congrFun h I
    rw [← this, RingEquiv.apply_symm_apply]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isFractionRing_of_isPoint (R : Subalgebra k K) (hR : IsPoint R) : IsFractionRing R K := by
  obtain ⟨A, hA, P, -, hRe⟩ := hR
  have hAR : A ≤ R := by
    rw [hRe]; intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
  refine IsFractionRing.of_field R K fun z => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hA.2.1 z
  exact ⟨⟨a, hAR ha⟩, ⟨b, hAR hb⟩, rfl⟩

theorem isFrobeniusFinite_residueField (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsLocalRing R] [CharP R p]
    [CharP (ResidueField R) p] (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p R) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p (ResidueField R) := by
  unfold Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsFrobeniusFinite at *
  have hc : (frobenius (ResidueField R) p).comp (residue R) = (residue R).comp (frobenius R p) := by
    ext x; simp [frobenius_def, map_pow]
  apply RingHom.Finite.of_comp_finite (f := residue R)
  rw [hc]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ residue_surjective) h

theorem exists_pBasis_lifts_hasPDegree_add (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k] (hReg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeFractionRingRegularLocal.{u} p)
    (hFF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasUniquePDegreeOfFrobeniusFinite.{u} p) (R : Subalgebra k K) (hR : IsPoint R) [hRR : IsRegularLocalRing R] :
    ∃ (d : ℕ) (Wl : Fin d → R), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (fun i => residue R (Wl i)) ∧
      ∀ n : ℕ, ringKrullDim R = n → HasPDegree (ringExpChar K) K (n + d) := by
  haveI : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP (ResidueField R) p :=
    charP_of_injective_algebraMap (algebraMap k (ResidueField R)).injective p
  have hFR := isFrobeniusFinite_of_isPoint p R hR
  have hFk := isFrobeniusFinite_residueField p R hFR
  obtain ⟨⟨d, Wb, hWb⟩, -⟩ := hFF (ResidueField R) hFk
  choose Wl hWl using fun i => residue_surjective (Wb i)
  refine ⟨d, Wl, ?_, fun n hn => ?_⟩
  · have : (fun i => residue R (Wl i)) = Wb := funext hWl
    rw [this]; exact hWb
  · obtain ⟨t, ht⟩ := hReg R hRR hFR n d hn ⟨Wb, hWb⟩
    haveI := isFractionRing_of_isPoint R hR
    rw [ringExpChar.eq K p]
    exact ⟨_, isPBasis_map_ringEquiv p (FractionRing.algEquiv R K).toRingEquiv t ht⟩

theorem exists_regularSystemOfParameters (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    ∃ (n : ℕ) (z : Fin n → R), Ideal.span (Set.range z) = maximalIdeal R ∧ ringKrullDim R = n := by
  have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  refine ⟨s.card, fun i => (s.equivFin.symm i : R), ?_, ?_⟩
  · have : Set.range (fun i => (s.equivFin.symm i : R)) = (s : Set R) := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
      · intro hx; exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    rw [this]; exact hspan
  · rw [hs, ← IsRegularLocalRing.spanFinrank_maximalIdeal]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radical_eq_of_one_mem_spanIn (R : Subalgebra k K) (S : Set K) (h : (1 : K) ∈ Desingularization.LogRegularModels.spanIn R S) :
    Desingularization.LogRegularModels.radical R S = (R : Set K) := by
  ext f
  exact ⟨fun h => h.1, fun hf => ⟨hf, 0, by simpa using h⟩⟩

theorem isLogRegularFFinite_of_isRegularLocalRing_of_one_mem (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k] (hReg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeFractionRingRegularLocal.{u} p)
    (hFF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasUniquePDegreeOfFrobeniusFinite.{u} p) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R)
    [IsRegularLocalRing R] (h1 : (1 : K) ∈ π R) : IsLogRegularFFinite π R := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨d, Wl, hW, hcnt⟩ := exists_pBasis_lifts_hasPDegree_add p hReg hFF R hR
  obtain ⟨n, z, hz, hn⟩ := exists_regularSystemOfParameters R
  have hpK : ringExpChar K = p := ringExpChar.eq K p
  refine ⟨{
    r := 0, c := n, d := d
    e := fun i => i.elim0
    Q := ⊥
    y := fun i => (z i : K)
    W := fun i => (Wl i : K)
    fg := AddSubmonoid.FG.bot
    sat := fun a _ _ _ => by rw [Subsingleton.elim a 0]; exact zero_mem _
    gen := eq_top_iff.2 fun a _ => by rw [Subsingleton.elim a 0]; exact zero_mem _
    maxl := ?_
    res := by rw [hpK]; exact isResidueFieldPBasis_of_isPBasis_residue p R Wl hW
    dim := by rw [Nat.zero_add]; exact hcnt n hn
    bdry := ⟨0, zero_mem _, fun a _ => ⟨0, by rw [Subsingleton.elim (0 • 0 - a) 0]; exact zero_mem _⟩, ?_⟩ }⟩
  · have e1 : ({f | ∃ a ∈ (⊥ : AddSubmonoid (Fin 0 → ℤ)), a ≠ 0 ∧
        f = ((∏ i, (fun i : Fin 0 => (i.elim0 : Kˣ)) i ^ a i : Kˣ) : K)} ∪ Set.range (fun i => (z i : K))) =
        (fun x : R => (x : K)) '' Set.range z := by
      ext f
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_image, Set.mem_range]
      constructor
      · rintro (⟨a, -, ha, -⟩ | ⟨i, rfl⟩)
        · exact absurd (Subsingleton.elim a 0) ha
        · exact ⟨z i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
        exact Or.inr ⟨i, rfl⟩
    rw [e1]
    exact nonUnits_eq_spanIn_of_span_eq_maximalIdeal R _ hz
  · rw [radical_eq_of_one_mem_spanIn R _ (Submodule.subset_span h1), radical_eq_of_one_mem_spanIn R]
    apply Submodule.subset_span
    simp

theorem isPoint_of_mem_of_isNormalVariety {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

def nonnegOrthant (r : ℕ) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  zero_mem' := fun _ => le_rfl
  add_mem' := fun ha hb i => add_nonneg (ha i) (hb i)

theorem mem_nonnegOrthant {r : ℕ} (a : Fin r → ℤ) : a ∈ nonnegOrthant r ↔ ∀ i, 0 ≤ a i := Iff.rfl

theorem nonnegOrthant_eq_closure_single (r : ℕ) :
    nonnegOrthant r = AddSubmonoid.closure (Set.range fun i : Fin r => Pi.single i (1 : ℤ)) := by
  apply le_antisymm
  · intro a ha
    have : a = ∑ i, (a i).toNat • Pi.single i (1 : ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, Int.toNat_of_nonneg (ha j)]
      exact ha j
    rw [this]
    exact sum_mem fun i _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
  · rw [AddSubmonoid.closure_le]
    rintro _ ⟨i, rfl⟩ j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]

theorem nonnegOrthant_fg (r : ℕ) : (nonnegOrthant r).FG :=
  (AddSubmonoid.fg_iff _).2 ⟨_, (nonnegOrthant_eq_closure_single r).symm, Set.finite_range _⟩

theorem mem_nonnegOrthant_of_nsmul_mem (r : ℕ) : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ nonnegOrthant r → a ∈ nonnegOrthant r := by
  intro a n hn ha i
  have := ha i
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  by_contra h
  push_neg at h
  have : (n : ℤ) * a i < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) h
  omega

theorem closure_nonnegOrthant_eq_top (r : ℕ) : AddSubgroup.closure (nonnegOrthant r : Set (Fin r → ℤ)) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  have e : a = (fun i => max (a i) 0) - (fun i => max (-a i) 0) := by
    ext i; simp only [Pi.sub_apply]; omega
  rw [e]
  exact sub_mem (AddSubgroup.subset_closure fun i => le_max_right _ _)
    (AddSubgroup.subset_closure fun i => le_max_right _ _)

theorem ne_zero_of_span_eq_maximalIdeal_of_ringKrullDim_eq (R : Type u) [CommRing R] [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hd : ringKrullDim R = m) (j : Fin m) : z j ≠ 0 := by
  intro h0
  have h1 : (maximalIdeal R).spanFinrank = m := by
    have := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hd] at this; exact_mod_cast this
  have h2 : Submodule.span R (Set.range z \ {0}) = maximalIdeal R := by
    rw [Submodule.span_sdiff_singleton_zero]; exact hz
  have h3 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) ((Set.finite_range z).diff (s := Set.range z) (t := {0}))
  rw [h2, h1] at h3
  have h4 : (Set.range z \ {0}).ncard = (Set.range z).ncard - 1 :=
    Set.ncard_diff_singleton_of_mem ⟨j, h0⟩
  have h5 : (Set.range z).ncard ≤ m := by
    rw [← Set.image_univ]
    refine (Set.ncard_image_le).trans ?_
    simp
  have : 0 < m := Fin.pos j
  omega

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coe_prod_zpow_of_nonneg {r : ℕ} (e : Fin r → Kˣ) (b : Fin r → ℤ) (hb : ∀ i, 0 ≤ b i) :
    ((∏ i, e i ^ b i : Kˣ) : K) = ∏ i, (e i : K) ^ (b i).toNat := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg (hb i)]

theorem coe_prod_zpow_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) :
    ((∏ l, e l ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) l : Kˣ) : K) = e i := by
  rw [coe_prod_zpow_of_nonneg e _ (fun l => by by_cases h : l = i <;> simp [Pi.single_apply, h])]
  rw [Finset.prod_eq_single i]
  · simp
  · intro l _ hl; simp [Pi.single_apply, hl]
  · simp

theorem isStrictNormalCrossingsFFinite_of_isRegularLocalRing (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k] (hReg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeFractionRingRegularLocal.{u} p)
    (hFF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasUniquePDegreeOfFrobeniusFinite.{u} p) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R)
    [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R) (S : Finset (Fin m))
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hd : ringKrullDim R = m)
    (hrad : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i ∈ S, z i : R) : K)}) : IsStrictNormalCrossingsFFinite π R := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨d, Wl, hW, hcnt⟩ := exists_pBasis_lifts_hasPDegree_add p hReg hFF R hR
  have hpK : ringExpChar K = p := ringExpChar.eq K p
  have hne : ∀ j, (z j : K) ≠ 0 := fun j h => ne_zero_of_span_eq_maximalIdeal_of_ringKrullDim_eq R z hz hd j (Subtype.ext h)
  let sS : Fin S.card → Fin m := fun i => (S.equivFin.symm i : Fin m)
  let sC : Fin Sᶜ.card → Fin m := fun i => (Sᶜ.equivFin.symm i : Fin m)
  let e : Fin S.card → Kˣ := fun i => Units.mk0 (z (sS i) : K) (hne _)
  have he : ∀ i, (e i : K) = z (sS i) := fun i => rfl
  have hcard : S.card + Sᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  refine ⟨{
    r := S.card, c := Sᶜ.card, d := d
    e := e
    Q := nonnegOrthant S.card
    y := fun i => (z (sC i) : K)
    W := fun i => (Wl i : K)
    fg := nonnegOrthant_fg _
    sat := mem_nonnegOrthant_of_nsmul_mem _
    gen := closure_nonnegOrthant_eq_top _
    maxl := ?_
    res := by rw [hpK]; exact isResidueFieldPBasis_of_isPBasis_residue p R Wl hW
    dim := by rw [hcard]; exact hcnt m hd
    bdry := ⟨fun _ => 1, fun _ => zero_le_one, fun a ha => ⟨∑ i, (a i).toNat, fun i => ?_⟩, ?_⟩ }, mem_nonnegOrthant⟩
  · rw [nonUnits_eq_spanIn_of_span_eq_maximalIdeal R (Set.range z) hz]
    unfold Desingularization.LogRegularModels.spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hj : j ∈ S
      · refine Submodule.subset_span (Or.inl ⟨Pi.single (S.equivFin ⟨j, hj⟩) 1, fun l => ?_, ?_, ?_⟩)
        · by_cases h : l = S.equivFin ⟨j, hj⟩ <;> simp [Pi.single_apply, h]
        · intro h
          have := congrFun h (S.equivFin ⟨j, hj⟩)
          simp at this
        · rw [coe_prod_zpow_single, he]
          simp [sS]
      · have hj' : j ∈ Sᶜ := Finset.mem_compl.2 hj
        refine Submodule.subset_span (Or.inr ⟨Sᶜ.equivFin ⟨j, hj'⟩, ?_⟩)
        simp [sC]
    · rw [Submodule.span_le]
      rintro f (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
          by_contra h; push_neg at h; exact ha0 (funext h)
        have hpos : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
        set b : Fin S.card → ℤ := a - Pi.single i 1 with hb
        have hb0 : ∀ l, 0 ≤ b l := by
          intro l
          by_cases h : l = i
          · subst h; simp [hb]; omega
          · simp [hb, Pi.single_apply, h]; exact ha l
        have hsplit : (∏ l, e l ^ a l : Kˣ) = (∏ l, e l ^ b l) * ∏ l, e l ^ (Pi.single i (1 : ℤ) : Fin S.card → ℤ) l := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [← zpow_add]
          congr 1
          simp [hb]
        have hmem : ((∏ l, e l ^ b l : Kˣ) : K) ∈ R := by
          rw [coe_prod_zpow_of_nonneg e b hb0]
          exact prod_mem fun l _ => pow_mem (by rw [he]; exact (z (sS l)).2) _
        rw [hsplit, Units.val_mul, coe_prod_zpow_single, he]
        have : ((∏ l, e l ^ b l : Kˣ) : K) * (z (sS i) : K) = (⟨_, hmem⟩ : R) • (z (sS i) : K) := by
          rw [Algebra.smul_def]; rfl
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z (sS i), ⟨_, rfl⟩, rfl⟩)
      · exact Submodule.subset_span ⟨z (sC i), ⟨_, rfl⟩, rfl⟩
  · have h1 : (a i).toNat ≤ ∑ l, (a l).toNat :=
      Finset.single_le_sum (f := fun l => (a l).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 := Int.toNat_of_nonneg (ha i)
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]
    omega
  · rw [hrad]
    congr 2
    rw [SubmonoidClass.coe_finsetProd, Units.coe_prod]
    rw [← Finset.prod_coe_sort S, ← Equiv.prod_comp S.equivFin.symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [he, sS]

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.RegularPointGood

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes IsLocalRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.RegularPointGood

section
variable (k : Type u) [Field k]

def RegularImpliesSnc : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R],
  IsPoint R → (IsRegularLocalRing R ∧ ∃ (m : ℕ) (z : Fin m → R) (S : Finset (Fin m)),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = m ∧
    Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i ∈ S, z i : R) : K)}) → IsStrictNormalCrossingsFFinite π R

def SncImpliesRegular : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R],
  IsPoint R → IsStrictNormalCrossingsFFinite π R → (IsRegularLocalRing R ∧ ∃ (m : ℕ) (z : Fin m → R) (S : Finset (Fin m)),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = m ∧
    Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i ∈ S, z i : R) : K)})

end

theorem regularPointIsGood_of_pDegreeFractionRingRegularLocal (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hReg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeFractionRingRegularLocal.{u} p) (hFF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasUniquePDegreeOfFrobeniusFinite.{u} p) : RegularPointIsGood.{u} k := by
  intro K _ _ W π hW R hR hRR h1
  exact isLogRegularFFinite_of_isRegularLocalRing_of_one_mem p hReg hFF π R (isPoint_of_mem_of_isNormalVariety hW hR) h1

theorem regularImpliesSnc_of_pDegreeFractionRingRegularLocal (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hReg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeFractionRingRegularLocal.{u} p) (hFF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasUniquePDegreeOfFrobeniusFinite.{u} p) : RegularImpliesSnc.{u} k := by
  intro K _ _ π R _ hR h
  haveI := h.1
  obtain ⟨m, z, S, hz, hd, hrad⟩ := h.2
  exact isStrictNormalCrossingsFFinite_of_isRegularLocalRing p hReg hFF π R hR z S hz hd hrad

theorem sncIffRegularMonomialBoundary_of_sncImpliesRegular (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hReg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeFractionRingRegularLocal.{u} p) (hFF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasUniquePDegreeOfFrobeniusFinite.{u} p) (hMp : SncImpliesRegular.{u} k) :
    SncIffRegularMonomialBoundary.{u} k := by
  intro K _ _ π R _ hR
  exact ⟨hMp K π R hR, regularImpliesSnc_of_pDegreeFractionRingRegularLocal k p hReg hFF K π R hR⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
