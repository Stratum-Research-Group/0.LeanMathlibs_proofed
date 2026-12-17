import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Uniformization.DerivationCotangentLinearPart
import Foliation.Algebra.EssentiallyEtaleDefs
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall
import Foliation.Curves.Local.Derivations.DerivationKernelSubfield

open scoped NNReal
open IsLocalRing

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations

section Defs

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

def chartWithResidueField (c : TowerChart F T) (kap2 : IntermediateField k Ω) : TowerChart F T :=
  { c with residueField := kap2 }

structure IsResidueFieldEnlargement (c : TowerChart F T) (kap2 : IntermediateField k Ω) : Prop where
  kap_le : c.residueField ≤ kap2
  le_residueCoordAlgClosure : kap2 ≤ residueCoordAlgClosure F
  exists_finset_eq_adjoin : ∃ S : Finset Ω, kap2 = IntermediateField.adjoin k (Set.range F.residueCoord ∪ (S : Set Ω))

def MeetsRequirements (c : TowerChart F T) (Req : ℕ → (T.Index → Ω × ℝ) → Finset Ω)
    (E Ep : ℕ → (T.Index → Ω × ℝ) → Finset ℝ) (cs : ℕ → (T.Index → Ω × ℝ) → Finset Ω) : Prop :=
  ∀ j ≤ T.numBlocks, (↑(Req j c.dataPairs) : Set Ω) ⊆ c.stageRing j ∧ (∀ e ∈ E j c.dataPairs, e ∈ c.lattice) ∧
    (∀ e ∈ Ep j c.dataPairs, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧ (↑(cs j c.dataPairs) : Set Ω) ⊆ c.residueField

variable (c : TowerChart F T) (kap2 : IntermediateField k Ω)

@[simp] lemma chartWithResidueField_kap : (chartWithResidueField c kap2).residueField = kap2 := rfl
@[simp] lemma chartWithResidueField_gam : (chartWithResidueField c kap2).exponent = c.exponent := rfl
@[simp] lemma chartWithResidueField_a : (chartWithResidueField c kap2).center = c.center := rfl
@[simp] lemma chartWithResidueField_rho : (chartWithResidueField c kap2).radius = c.radius := rfl

@[simp] lemma chartWithResidueField_xp : (chartWithResidueField c kap2).monomial = c.monomial := rfl

@[simp] lemma chartWithResidueField_Lat : (chartWithResidueField c kap2).lattice = c.lattice := rfl

@[simp] lemma chartWithResidueField_u : (chartWithResidueField c kap2).normalizedCoord = c.normalizedCoord := rfl

@[simp] lemma chartWithResidueField_dat : (chartWithResidueField c kap2).dataPairs = c.dataPairs := rfl
@[simp] lemma chartWithResidueField_blockData : (chartWithResidueField c kap2).blockData = c.blockData := rfl
@[simp] lemma chartWithResidueField_monomialProd : (chartWithResidueField c kap2).monomialProd = c.monomialProd := rfl
@[simp] lemma chartWithResidueField_coord : (chartWithResidueField c kap2).coord = c.coord := rfl

@[simp] lemma chartWithResidueField_basisDerivation : (chartWithResidueField c kap2).basisDerivation = c.basisDerivation := rfl

def ChartWithResidueFieldLocalIndEtale (h : c.stageRing T.numBlocks ≤ (chartWithResidueField c kap2).stageRing T.numBlocks) : Prop :=
  letI := (Subalgebra.inclusion h).toRingHom.toAlgebra
  Algebra.LocalIndEtale (c.stageRing T.numBlocks) ((chartWithResidueField c kap2).stageRing T.numBlocks)

end Defs

section Abstract

theorem mem_maximalIdeal_of_sum_mem_sq_of_krullDim {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {ι : Type*} [Fintype ι] (w : ι → R) (hw : maximalIdeal R = Ideal.span (Set.range w))
    (hdim : ringKrullDim R = ((Fintype.card ι : ℕ) : WithBot ℕ∞)) :
    ∀ r : ι → R, ∑ i, r i * w i ∈ maximalIdeal R ^ 2 → ∀ i, r i ∈ maximalIdeal R := by
  classical
  have hwm : ∀ i, w i ∈ maximalIdeal R := fun i => hw ▸ Ideal.subset_span ⟨i, rfl⟩
  set f : ι → CotangentSpace R := fun i => (maximalIdeal R).toCotangent ⟨w i, hwm i⟩ with hf
  have hsum : ∀ (c : ι → R) (hx : ∑ i, c i * w i ∈ maximalIdeal R),
      (maximalIdeal R).toCotangent ⟨∑ i, c i * w i, hx⟩ = ∑ i, residue R (c i) • f i := by
    intro c hx
    have e : (⟨∑ i, c i * w i, hx⟩ : maximalIdeal R) = ∑ i, c i • (⟨w i, hwm i⟩ : maximalIdeal R) := by
      apply Subtype.ext
      simp [smul_eq_mul]
    rw [e, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, residue_smul_cotangentSpace]
  have hspan : ⊤ ≤ Submodule.span (ResidueField R) (Set.range f) := by
    rintro v -
    obtain ⟨⟨x, hx⟩, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
    have hx' : x ∈ Ideal.span (Set.range w) := hw ▸ hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hx'
    subst hc
    rw [hsum c hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle1 : Module.finrank (ResidueField R) (CotangentSpace R) ≤ Fintype.card ι := by
    have h1 := finrank_range_le_card (R := ResidueField R) f
    have h2 : Submodule.span (ResidueField R) (Set.range f) = ⊤ := top_le_iff.1 hspan
    unfold Set.finrank at h1
    rw [h2, finrank_top] at h1
    exact h1
  have hle2 : Fintype.card ι ≤ Module.finrank (ResidueField R) (CotangentSpace R) := by
    have h := ringKrullDim_le_spanFinrank_maximalIdeal R
    rw [hdim, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h
    exact_mod_cast h
  have hli : LinearIndependent (ResidueField R) f :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (le_antisymm hle2 hle1)
  intro r hr i
  have hx : ∑ i, r i * w i ∈ maximalIdeal R :=
    Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hwm i)
  have h0 : ∑ i, residue R (r i) • f i = 0 := by
    rw [← hsum r hx, Ideal.toCotangent_eq_zero]
    exact hr
  have := Fintype.linearIndependent_iff.1 hli (fun i => residue R (r i)) h0 i
  exact (residue_eq_zero_iff _).1 this

theorem derivation_mem_maximalIdeal_sq {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] [IsLocalRing S]
    (V : Derivation k S S) (hV : ∀ s, V s ∈ maximalIdeal S) {q : S} (hq : q ∈ maximalIdeal S ^ 2) :
    V q ∈ maximalIdeal S ^ 2 := by
  rw [sq] at hq ⊢
  refine Submodule.mul_induction_on hq (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul ha (hV b)) (Ideal.mul_mem_mul hb (hV a))
  · rw [map_add]; exact add_mem hx hy

theorem derivation_iterate_mul_sub_mem_maximalIdeal_sq {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] [IsLocalRing S]
    (V : Derivation k S S) (hV : ∀ s, V s ∈ maximalIdeal S) (r : S) {x : S} (hx : x ∈ maximalIdeal S)
    (n : ℕ) : (⇑V)^[n] (r * x) - r * (⇑V)^[n] x ∈ maximalIdeal S ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e : (⇑V)^[n] (r * x) = r * (⇑V)^[n] x + ((⇑V)^[n] (r * x) - r * (⇑V)^[n] x) := by ring
    rw [e, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 : (⇑V)^[n] x * V r ∈ maximalIdeal S ^ 2 := by
      rw [sq]; exact Ideal.mul_mem_mul (iterate_derivation_mem_maximalIdeal V hV hx n) (hV r)
    have h2 := derivation_mem_maximalIdeal_sq V hV ih
    have : r * V ((⇑V)^[n] x) + (⇑V)^[n] x * V r + V ((⇑V)^[n] (r * x) - r * (⇑V)^[n] x) -
        r * V ((⇑V)^[n] x) = (⇑V)^[n] x * V r + V ((⇑V)^[n] (r * x) - r * (⇑V)^[n] x) := by ring
    rw [this]
    exact add_mem h1 h2

theorem isGood_iff_of_isLocalHom {k S R : Type*} [CommRing k] [CommRing S] [CommRing R] [Algebra k S]
    [Algebra k R] [IsLocalRing S] [IsLocalRing R] (φ : S →+* R) [IsLocalHom φ]
    {ι : Type*} [Fintype ι] (z : ι → S)
    (hzS : maximalIdeal S = Ideal.span (Set.range z))
    (hzR : maximalIdeal R = Ideal.span (Set.range fun i => φ (z i)))
    (hind : ∀ r : ι → R, ∑ i, r i * φ (z i) ∈ maximalIdeal R ^ 2 → ∀ i, r i ∈ maximalIdeal R)
    (VS : Derivation k S S) (VR : Derivation k R R) (hcomp : ∀ s, VR (φ s) = φ (VS s))
    (h1 : (∀ s, VS s ∈ maximalIdeal S) → ∀ r, VR r ∈ maximalIdeal R) :
    Statement.RankOne.IsLogCanonical k VS ↔ Statement.RankOne.IsLogCanonical k VR := by
  have hmap : ∀ x, φ x ∈ maximalIdeal R ↔ x ∈ maximalIdeal S := fun x =>
    ⟨fun h => (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h (hu.map φ),
     fun h => (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h (isUnit_of_map_unit φ x hu)⟩
  have hit : ∀ n s, (⇑VR)^[n] (φ s) = φ ((⇑VS)^[n] s) := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih => intro s; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcomp]
  have hmapsq : ∀ x ∈ maximalIdeal S ^ 2, φ x ∈ maximalIdeal R ^ 2 := by
    intro x hx
    have : Ideal.map φ (maximalIdeal S ^ 2) ≤ maximalIdeal R ^ 2 := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun y hy => Ideal.mem_comap.2 ((hmap y).2 hy)) 2
    exact this (Ideal.mem_map_of_mem φ hx)
  unfold Statement.RankOne.IsLogCanonical
  by_cases hS : ∃ s, VS s ∉ maximalIdeal S
  · obtain ⟨s, hs⟩ := hS
    exact ⟨fun _ => Or.inl ⟨φ s, by rw [hcomp, hmap]; exact hs⟩, fun _ => Or.inl ⟨s, hs⟩⟩
  have hVS : ∀ s, VS s ∈ maximalIdeal S := by push Not at hS; exact hS
  have hVR := h1 hVS
  have nR : ¬ ∃ r, VR r ∉ maximalIdeal R := by push Not; exact hVR
  rw [or_iff_right hS, or_iff_right nR]
  constructor
  · intro hg n
    obtain ⟨z0, hz0, hn⟩ := hg n
    refine ⟨φ z0, (hmap z0).2 hz0, fun hsq => hn ?_⟩
    rw [hit] at hsq
    have hsm : (⇑VS)^[n] z0 ∈ maximalIdeal S := iterate_derivation_mem_maximalIdeal VS hVS hz0 n
    have hsm' : (⇑VS)^[n] z0 ∈ Ideal.span (Set.range z) := hzS ▸ hsm
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hsm'
    rw [← hc, map_sum] at hsq
    simp only [map_mul] at hsq
    have hcm : ∀ i, c i ∈ maximalIdeal S := fun i => (hmap _).1 (hind _ hsq i)
    rw [← hc, sq]
    exact Submodule.sum_mem _ fun i _ =>
      Ideal.mul_mem_mul (hcm i) (hzS ▸ Ideal.subset_span ⟨i, rfl⟩)
  · intro hg n
    by_contra hcon
    push Not at hcon
    obtain ⟨w0, hw0, hn⟩ := hg n
    apply hn
    have hw' : w0 ∈ Ideal.span (Set.range fun i => φ (z i)) := hzR ▸ hw0
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hw'
    rw [← hc]
    have hadd : ∀ (s : Finset ι), (⇑VR)^[n] (∑ i ∈ s, c i * φ (z i)) =
        ∑ i ∈ s, (⇑VR)^[n] (c i * φ (z i)) := by
      intro s
      have : (⇑VR)^[n] = ⇑((VR.toLinearMap.restrictScalars k) ^ n) := by
        rw [Module.End.coe_pow]; rfl
      rw [this, map_sum]
    rw [hadd]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hzi : φ (z i) ∈ maximalIdeal R := (hmap _).2 (hzS ▸ Ideal.subset_span ⟨i, rfl⟩)
    have e := derivation_iterate_mul_sub_mem_maximalIdeal_sq VR hVR (c i) hzi n
    have e2 : c i * (⇑VR)^[n] (φ (z i)) ∈ maximalIdeal R ^ 2 := by
      rw [hit]
      exact Ideal.mul_mem_left _ _ (hmapsq _ (hcon _ (hzS ▸ Ideal.subset_span ⟨i, rfl⟩)))
    have := add_mem e e2
    rwa [sub_add_cancel] at this

end Abstract

section Helpers
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem self_subset_henselizationIn (C : Set Ω) : C ⊆ henselizationIn k C := by
  intro x hx
  rw [henselizationIn, SetLike.mem_coe, Algebra.mem_sInf]
  rintro H ⟨hCH, -⟩
  exact hCH hx

theorem henselizationIn_mono_set {C C' : Set Ω} (h : C ⊆ C') : henselizationIn k C ≤ henselizationIn k C' :=
  le_sInf fun _ hH => sInf_le ⟨h.trans hH.1, hH.2⟩

theorem ring_zero_eq (c : TowerChart F T) : c.stageRing 0 = henselizationIn k ((c.residueField : Set Ω) ∪ Set.range c.monomial) := rfl

theorem ring_succ_eq (c : TowerChart F T) (j : ℕ) : c.stageRing (j + 1) =
    if h : j < T.numBlocks then henselizationIn k ((c.stageRing j : Set Ω) ∪ Set.range (fun t => c.normalizedCoord ⟨⟨j, h⟩, t⟩)) else c.stageRing j :=
  rfl

theorem ring_le_succ (c : TowerChart F T) (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  rw [ring_succ_eq]
  split_ifs
  · exact fun x hx => self_subset_henselizationIn _ (Or.inl hx)
  · exact le_rfl

theorem ring_monotone (c : TowerChart F T) : Monotone c.stageRing := monotone_nat_of_le_succ (ring_le_succ c)

theorem chartParam_mem_ring (c : TowerChart F T) (i : Fin F.valueRank) (j : ℕ) : c.monomial i ∈ c.stageRing j :=
  ring_monotone c (Nat.zero_le j) (self_subset_henselizationIn _ (Or.inr ⟨i, rfl⟩))

theorem uParam_mem_ring (c : TowerChart F T) (p : T.Index) {j : ℕ} (hj : p.1.val < j) : c.normalizedCoord p ∈ c.stageRing j := by
  refine ring_monotone c hj ?_
  rw [ring_succ_eq, dif_pos p.1.2]
  exact self_subset_henselizationIn _ (Or.inr ⟨p.2, rfl⟩)

theorem ring_le_chartWithResidueField {c : TowerChart F T} {kap2 : IntermediateField k Ω} (h : c.residueField ≤ kap2) :
    ∀ j, c.stageRing j ≤ (chartWithResidueField c kap2).stageRing j := by
  intro j
  induction j with
  | zero =>
    rw [ring_zero_eq, ring_zero_eq]
    exact henselizationIn_mono_set (Set.union_subset_union_left _ fun x hx => h hx)
  | succ j ih =>
    rw [ring_succ_eq, ring_succ_eq]
    split_ifs
    · exact henselizationIn_mono_set (Set.union_subset_union_left _ fun x hx => ih hx)
    · exact ih

end Helpers

section Main

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
variable {c : TowerChart F T} {kap2 : IntermediateField k Ω}

theorem ring_le_chartWithResidueField_of_kap_le (h : c.residueField ≤ kap2) : ∀ j, c.stageRing j ≤ (chartWithResidueField c kap2).stageRing j :=
  ring_le_chartWithResidueField h

theorem isChart_chartWithResidueField (hc : c.IsTowerChart) (hk : IsResidueFieldEnlargement c kap2) : (chartWithResidueField c kap2).IsTowerChart where
  isBaseChart := { residueField_le := hk.le_residueCoordAlgClosure, residueField_fg := hk.exists_finset_eq_adjoin, exponent_pos := hc.isBaseChart.exponent_pos,
                   exponent_linearIndependent := hc.isBaseChart.exponent_linearIndependent, exponent_mem := hc.isBaseChart.exponent_mem, addValReal_valueCoord_mem_lattice := hc.isBaseChart.addValReal_valueCoord_mem_lattice }
  isBlockData := hc.isBlockData
  radius_mem_lattice := hc.radius_mem_lattice
  center_mem := fun p => by
    obtain ⟨n, hn⟩ := hc.center_mem p
    exact ⟨n, ring_le_chartWithResidueField hk.kap_le _ hn⟩

theorem meetsRequirements_chartWithResidueField (h : c.residueField ≤ kap2) {Req : ℕ → (T.Index → Ω × ℝ) → Finset Ω}
    {E Ep : ℕ → (T.Index → Ω × ℝ) → Finset ℝ} {cs : ℕ → (T.Index → Ω × ℝ) → Finset Ω}
    (hm : MeetsRequirements c Req E Ep cs) : MeetsRequirements (chartWithResidueField c kap2) Req E Ep cs := by
  intro j hj
  obtain ⟨h1, h2, h3, h4⟩ := hm j hj
  exact ⟨h1.trans (ring_le_chartWithResidueField h j), h2, fun e he => ⟨ring_le_chartWithResidueField h 0 (h3 e he).1, (h3 e he).2⟩,
    h4.trans fun x hx => h hx⟩

theorem memMonomialMul_chartWithResidueField (h : c.residueField ≤ kap2) {j : ℕ} {N : ℝ} {x : Ω} (hx : c.MemMonomialMul j N x) :
    (chartWithResidueField c kap2).MemMonomialMul j N x := by
  unfold TowerChart.MemMonomialMul at hx ⊢
  exact ⟨hx.1, ring_le_chartWithResidueField h j hx.2.1, ring_le_chartWithResidueField h 0 hx.2.2⟩

theorem isMonomialTimesUnit_chartWithResidueField (h : c.residueField ≤ kap2) {j : ℕ} {γ : ℝ} {x : Ω} (hx : c.IsMonomialTimesUnit j γ x) :
    (chartWithResidueField c kap2).IsMonomialTimesUnit j γ x := by
  unfold TowerChart.IsMonomialTimesUnit at hx ⊢
  exact ⟨hx.1, hx.2.1, ring_le_chartWithResidueField h j hx.2.2.1, ring_le_chartWithResidueField h j hx.2.2.2.1, ring_le_chartWithResidueField h 0 hx.2.2.2.2⟩

theorem memRingLocalizedBounded_chartWithResidueField (h : c.residueField ≤ kap2) {j : ℕ} {x : Ω} (hx : c.MemRingLocalizedBounded j x) :
    (chartWithResidueField c kap2).MemRingLocalizedBounded j x := by
  obtain ⟨C, h1, h2, h3, h4⟩ := hx
  exact ⟨C, h1, h2, ring_le_chartWithResidueField h j h3, ring_le_chartWithResidueField h 0 h4⟩

theorem mem_Rx_chartWithResidueField (h : c.residueField ≤ kap2) {j : ℕ} {x : Ω} (hx : x ∈ c.ringLocalizedMonomial j) :
    x ∈ (chartWithResidueField c kap2).ringLocalizedMonomial j := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, ring_le_chartWithResidueField h j hn⟩

theorem monomialGe_chartWithResidueField (h : c.residueField ≤ kap2) {N N' : ℝ} (hx : c.MonomialGe N N') : (chartWithResidueField c kap2).MonomialGe N N' := by
  unfold TowerChart.MonomialGe at hx ⊢
  exact ⟨hx.1, hx.2.1, ring_le_chartWithResidueField h 0 hx.2.2⟩

theorem mem_normLtOneInSubalgebra_chartWithResidueField_zero (h : c.residueField ≤ kap2) {x : Ω} (hx : x ∈ normLtOneInSubalgebra (c.stageRing 0)) :
    x ∈ normLtOneInSubalgebra ((chartWithResidueField c kap2).stageRing 0) :=
  ⟨ring_le_chartWithResidueField h 0 hx.1, hx.2⟩

theorem lam_subset_chartWithResidueField (hC10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart)
    (hk : IsResidueFieldEnlargement c kap2) : c.logDerivations ⊆ (chartWithResidueField c kap2).logDerivations := by
  intro θ hθ
  obtain ⟨g, hg, rfl⟩ := (hC10 T hT c hc).2.2.1 θ hθ
  exact (hC10 T hT _ (isChart_chartWithResidueField hc hk)).2.2.2.1 g (fun e => ring_le_chartWithResidueField hk.kap_le _ (hg e))

end Main

section GoodProof

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

noncomputable def restrictFieldDerivationToSubalgebra {R : Subalgebra k Ω} {L : IntermediateField k Ω} (hRL : ∀ s ∈ R, s ∈ L)
    (V : Derivation k L L) (hV : ∀ s : L, (s : Ω) ∈ R → ((V s : L) : Ω) ∈ R) : Derivation k R R :=
  Derivation.mk'
    { toFun := fun s => ⟨((V ⟨s, hRL s s.2⟩ : L) : Ω), hV _ s.2⟩
      map_add' := fun a b => by
        apply Subtype.ext
        have e : (⟨((a + b : R) : Ω), hRL _ (a + b).2⟩ : L) = ⟨a, hRL a a.2⟩ + ⟨b, hRL b b.2⟩ := rfl
        simp only [e, map_add]
        rfl
      map_smul' := fun r a => by
        apply Subtype.ext
        have e : (⟨((r • a : R) : Ω), hRL _ (r • a).2⟩ : L) = r • (⟨a, hRL a a.2⟩ : L) := rfl
        simp only [e]
        rw [Derivation.map_smul]
        rfl }
    (fun a b => by
      apply Subtype.ext
      have e : (⟨((a * b : R) : Ω), hRL _ (a * b).2⟩ : L) = ⟨a, hRL a a.2⟩ * ⟨b, hRL b b.2⟩ := rfl
      simp only [LinearMap.coe_mk, AddHom.coe_mk, e, Derivation.leibniz, smul_eq_mul]
      rfl)

theorem restrictFieldDerivationToSubalgebra_apply {R : Subalgebra k Ω} {L : IntermediateField k Ω} (hRL : ∀ s ∈ R, s ∈ L)
    (V : Derivation k L L) (hV : ∀ s : L, (s : Ω) ∈ R → ((V s : L) : Ω) ∈ R) (s : R) :
    ((restrictFieldDerivationToSubalgebra hRL V hV s : R) : Ω) = ((V ⟨s, hRL s s.2⟩ : L) : Ω) := rfl

theorem restrictFieldDerivationToSubalgebra_iterate {R : Subalgebra k Ω} {L : IntermediateField k Ω} (hRL : ∀ s ∈ R, s ∈ L)
    (V : Derivation k L L) (hV : ∀ s : L, (s : Ω) ∈ R → ((V s : L) : Ω) ∈ R) (n : ℕ) (s : R) :
    (((⇑(restrictFieldDerivationToSubalgebra hRL V hV))^[n] s : R) : Ω) = (((⇑V)^[n] ⟨s, hRL s s.2⟩ : L) : Ω) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

variable [IsUltrametricDist Ω]

theorem norm_finsetSum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem chartGood_iff_isGood_restrict {c : TowerChart F T} (hH : IsDominatedLocalSubring (c.stageRing T.numBlocks))
    (hRL : ∀ s ∈ c.stageRing T.numBlocks, s ∈ T.stageField F T.numBlocks) (V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hV : ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ((V s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks) :
    c.IsGoodDerivation V ↔ @Statement.RankOne.IsLogCanonical k _ _ _ _ (isLocalRing_of_isDominatedLocalSubring hH) (restrictFieldDerivationToSubalgebra hRL V hV) := by
  let _ := isLocalRing_of_isDominatedLocalSubring hH
  have hmax : ∀ a : c.stageRing T.numBlocks, a ∈ maximalIdeal (c.stageRing T.numBlocks) ↔ ‖(a : Ω)‖ < 1 :=
    fun a => mem_maximalIdeal_iff_norm_lt_one hH a
  have hm : idealSpanNormLtOne (c.stageRing T.numBlocks) = maximalIdeal (c.stageRing T.numBlocks) := by
    unfold idealSpanNormLtOne
    have : {a : c.stageRing T.numBlocks | ‖(a : Ω)‖ < 1} = (maximalIdeal (c.stageRing T.numBlocks) : Set (c.stageRing T.numBlocks)) := by
      ext a; exact (hmax a).symm
    rw [this, Ideal.span_eq]
  have hsq : ∀ z : c.stageRing T.numBlocks, (z : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks) ↔ z ∈ maximalIdeal (c.stageRing T.numBlocks) ^ 2 := by
    intro z
    rw [← hm]
    constructor
    · rintro ⟨a, ha, h⟩
      rwa [← Subtype.ext ha]
    · intro h; exact ⟨z, rfl, h⟩
  unfold TowerChart.IsGoodDerivation Statement.RankOne.IsLogCanonical
  refine or_congr ⟨fun ⟨s, hs, hn⟩ => ⟨⟨s, hs⟩, by rw [hmax]; exact hn⟩,
    fun ⟨s, hn⟩ => ⟨⟨s, hRL s s.2⟩, s.2, by rw [hmax] at hn; exact hn⟩⟩ (forall_congr' fun n => ?_)
  constructor
  · rintro ⟨s, ⟨hsR, hs1⟩, hn⟩
    refine ⟨⟨s, hsR⟩, (hmax _).2 hs1, fun h => hn ?_⟩
    have := (hsq _).2 h
    rwa [restrictFieldDerivationToSubalgebra_iterate] at this
  · rintro ⟨z, hz, hn⟩
    refine ⟨⟨z, hRL z z.2⟩, ⟨z.2, (hmax z).1 hz⟩, fun h => hn ((hsq _).1 ?_)⟩
    rwa [restrictFieldDerivationToSubalgebra_iterate]

theorem basisDerivation_isBasisDerivation (hC10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.IsBasisDerivation e (c.basisDerivation e) := by
  have hex : ∃ θ, c.IsBasisDerivation e θ := ((hC10 T hT c hc).1 e).exists
  unfold TowerChart.basisDerivation
  rw [dif_pos hex]
  exact hex.choose_spec

theorem coord_mem_ring {c : TowerChart F T} (hc : c.IsTowerChart) (hC7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.coord e ∈ c.stageRing T.numBlocks := by
  rcases e with i | j | p
  · exact chartParam_mem_ring c i _
  · obtain ⟨S, hS⟩ := hc.isBaseChart.residueField_fg
    have ht : F.residueCoord j ∈ c.residueField := by
      rw [hS]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
    exact ((hC7 T hT c hc).2 T.numBlocks le_rfl).2.2.2.2.2.2.2.2.2.1 ht
  · exact uParam_mem_ring c p p.1.2

theorem norm_paramDerivation_lt_one [CharZero k] (hC7 : ChartRingsRegularHenselisation K F) (hC10 : ChartDerivationLatticeBasis K F)
    (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (i : Fin F.valueRank) (s : T.stageField F T.numBlocks)
    (hs : (s : Ω) ∈ c.stageRing T.numBlocks) : ‖((c.basisDerivation (.inl i) s : T.stageField F T.numBlocks) : Ω)‖ < 1 := by
  classical
  set δ := c.basisDerivation (.inl i) with hδ
  have hb := basisDerivation_isBasisDerivation hC10 hT hc (.inl i)
  obtain ⟨hOL, hH, -, -, -, -, -, hsp, -, hkap, hres, -, -⟩ := (hC7 T hT c hc).2 T.numBlocks le_rfl
  have hRL : ∀ x ∈ c.stageRing T.numBlocks, x ∈ T.stageField F T.numBlocks := fun x hx => (hOL hx).1
  have hδR : ∀ x : T.stageField F T.numBlocks, (x : Ω) ∈ c.stageRing T.numBlocks → ((δ x : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks :=
    fun x hx => ((hC10 T hT c hc).2.1 (.inl i)).1 x hx

  have hker : residueCoordAlgClosure F ≤ derivationKernelField δ := by
    have hE : IntermediateField.adjoin k (Set.range F.residueCoord) ≤ derivationKernelField δ := by
      refine adjoin_le_derivationKernelField δ ?_
      rintro _ ⟨j, rfl⟩
      have htL : F.residueCoord j ∈ T.stageField F T.numBlocks := hRL _ (coord_mem_ring hc hC7 hT (.inr (.inl j)))
      refine ⟨htL, ?_⟩
      apply Subtype.ext
      have := hb (.inr (.inl j)) ⟨F.residueCoord j, htL⟩ rfl
      simpa using this
    have hL : relAlgClosure (IntermediateField.adjoin k (Set.range F.residueCoord)) ≤ T.stageField F T.numBlocks :=
      (residueCoordAlgClosure_le_frameFieldAlgClosure (F := F)).trans (BlockTower.L_mono T F (Nat.zero_le _))
    exact relAlgClosure_le_derivationKernelField δ hE hL
  obtain ⟨κ, hκ, hsκ⟩ := hres _ hs
  have hκR : κ ∈ c.stageRing T.numBlocks := hkap hκ
  have hκL : κ ∈ T.stageField F T.numBlocks := hRL _ hκR
  have hδκ : δ ⟨κ, hκL⟩ = 0 := by
    obtain ⟨_, h⟩ := hker (hc.isBaseChart.residueField_le hκ)
    exact h

  have key : ∀ x : c.stageRing T.numBlocks, x ∈ Ideal.span {s' : c.stageRing T.numBlocks | (∃ i, (s' : Ω) = c.monomial i) ∨
      ∃ p : T.Index, p.1.val < T.numBlocks ∧ (s' : Ω) = c.normalizedCoord p} →
      ‖((δ ⟨x, hRL x x.2⟩ : T.stageField F T.numBlocks) : Ω)‖ < 1 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hxG =>
      rcases hxG with ⟨i', hi'⟩ | ⟨p, -, hp⟩
      · have := hb (.inl i') ⟨x, hRL x x.2⟩ hi'
        rw [this]
        by_cases hii : (Sum.inl i : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) = .inl i'
        · rw [if_pos hii]
          simp only [Sum.isLeft_inl, if_true]
          show ‖c.monomial i‖ < 1
          rw [← Sum.inl.inj hii] at hi'
          rw [← hi']
          exact (hsp x).2 (Submodule.subset_span (Or.inl ⟨i', by rw [hi', Sum.inl.inj hii]⟩))
        · rw [if_neg hii]; simp
      · have := hb (.inr (.inr p)) ⟨x, hRL x x.2⟩ hp
        rw [this, if_neg (by simp)]; simp
    | zero =>
      have : (⟨((0 : c.stageRing T.numBlocks) : Ω), hRL _ (0 : c.stageRing T.numBlocks).2⟩ : T.stageField F T.numBlocks) = 0 := rfl
      rw [this, map_zero]; simp
    | add x y hx hy ihx ihy =>
      have : (⟨((x + y : c.stageRing T.numBlocks) : Ω), hRL _ (x + y).2⟩ : T.stageField F T.numBlocks) =
          ⟨x, hRL x x.2⟩ + ⟨y, hRL y y.2⟩ := rfl
      rw [this, map_add, IntermediateField.coe_add]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ihx ihy)
    | smul a x hx ihx =>
      have : (⟨((a • x : c.stageRing T.numBlocks) : Ω), hRL _ (a • x).2⟩ : T.stageField F T.numBlocks) =
          ⟨a, hRL a a.2⟩ * ⟨x, hRL x x.2⟩ := rfl
      rw [this, Derivation.leibniz, IntermediateField.coe_add, smul_eq_mul, smul_eq_mul,
        IntermediateField.coe_mul, IntermediateField.coe_mul]
      have hxn : ‖(x : Ω)‖ < 1 := (hsp x).2 hx
      have han : ‖(a : Ω)‖ ≤ 1 := hH.1.1 _ a.2
      have hδa : ‖((δ ⟨a, hRL a a.2⟩ : T.stageField F T.numBlocks) : Ω)‖ ≤ 1 := hH.1.1 _ (hδR _ a.2)
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) han) ihx
      · rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hδa) hxn
  have hmR : (s : Ω) - κ ∈ c.stageRing T.numBlocks := sub_mem hs hκR
  have hm := key ⟨(s : Ω) - κ, hmR⟩ ((hsp _).1 hsκ)
  have e : s = ⟨κ, hκL⟩ + ⟨(s : Ω) - κ, hRL _ hmR⟩ := by
    apply Subtype.ext; simp
  rw [e, map_add, hδκ, zero_add]
  exact hm

theorem norm_derivation_lt_one_chartWithResidueField [CharZero k] (hC7 : ChartRingsRegularHenselisation K F) (hC10 : ChartDerivationLatticeBasis K F)
    (hT : T.IsBlockTower F) {c : TowerChart F T} {kap2 : IntermediateField k Ω} (hc : c.IsTowerChart)
    (hk : IsResidueFieldEnlargement c kap2) {V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hV : V ∈ c.logDerivations)
    (h : ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1) :
    ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ (chartWithResidueField c kap2).stageRing T.numBlocks → ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1 := by
  classical
  have hc2 := isChart_chartWithResidueField hc hk
  obtain ⟨g, hg, hdec⟩ := (hC10 T hT c hc).2.2.1 V hV
  have happ : ∀ s : T.stageField F T.numBlocks, ((V s : T.stageField F T.numBlocks) : Ω) =
      ∑ e, ((g e : T.stageField F T.numBlocks) : Ω) * ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) := by
    intro s
    have := congrFun (congrArg Derivation.coeFnAddMonoidHom hdec) s
    simp only [map_sum, Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply,
      Derivation.smul_apply, smul_eq_mul] at this
    rw [this, IntermediateField.coe_sum]
    simp
  obtain ⟨hOL1, hH1, -⟩ := (hC7 T hT c hc).2 T.numBlocks le_rfl
  obtain ⟨hOL2, hH2, -⟩ := (hC7 T hT _ hc2).2 T.numBlocks le_rfl
  have hRL1 : ∀ x ∈ c.stageRing T.numBlocks, x ∈ T.stageField F T.numBlocks := fun x hx => (hOL1 hx).1
  have hgR : ∀ e, ‖((g e : T.stageField F T.numBlocks) : Ω)‖ ≤ 1 := fun e => hH1.1.1 _ (hg e)
  have hg_inr : ∀ e' : Fin F.residueTrdeg ⊕ T.Index, ‖((g (Sum.inr e') : T.stageField F T.numBlocks) : Ω)‖ < 1 := by
    intro e'
    have hmem := coord_mem_ring hc hC7 hT (Sum.inr e')
    have hv := h ⟨_, hRL1 _ hmem⟩ hmem
    rw [happ] at hv
    have hsum : ∑ e, ((g e : T.stageField F T.numBlocks) : Ω) *
        ((c.basisDerivation e ⟨c.coord (Sum.inr e'), hRL1 _ hmem⟩ : T.stageField F T.numBlocks) : Ω) = ((g (Sum.inr e') : T.stageField F T.numBlocks) : Ω) := by
      rw [Finset.sum_eq_single (Sum.inr e')]
      · rw [basisDerivation_isBasisDerivation hC10 hT hc (Sum.inr e') (Sum.inr e') _ rfl]; simp
      · intro b _ hb
        rw [basisDerivation_isBasisDerivation hC10 hT hc b (Sum.inr e') _ rfl, if_neg hb]; simp
      · intro hn; exact absurd (Finset.mem_univ _) hn
    rwa [hsum] at hv
  intro s hs
  rw [happ]
  refine norm_finsetSum_lt_one _ _ fun e _ => ?_
  rw [norm_mul]
  rcases e with i | e'
  · have hx := norm_paramDerivation_lt_one hC7 hC10 hT hc2 i s hs
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hgR _)) hx
  · have hb2 : ((c.basisDerivation (Sum.inr e') s : T.stageField F T.numBlocks) : Ω) ∈ (chartWithResidueField c kap2).stageRing T.numBlocks :=
      ((hC10 T hT _ hc2).2.1 (Sum.inr e')).1 s hs
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hH2.1.1 _ hb2)) (hg_inr e')

end GoodProof

section Main2

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}
variable {c : TowerChart F T} {kap2 : IntermediateField k Ω}

theorem good_iff_good_chartWithResidueField (hstd : IsStandardFramedSetup K F) (hC7 : ChartRingsRegularHenselisation K F) (hC10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F)
    (hc : c.IsTowerChart) (hk : IsResidueFieldEnlargement c kap2) {V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)}
    (hV : V ∈ c.logDerivations) : c.IsGoodDerivation V ↔ (chartWithResidueField c kap2).IsGoodDerivation V := by
  classical
  obtain ⟨⟨hCZ, hU, -⟩, -⟩ := hstd
  have := hCZ; have := hU
  have hc2 := isChart_chartWithResidueField hc hk
  obtain ⟨hOL1, hH1, -, -, -, -, -, hsp1, -, -, -, -, -⟩ := (hC7 T hT c hc).2 T.numBlocks le_rfl
  obtain ⟨hOL2, hH2, -, hN2, -, -, -, hsp2, hd2, -, -, -, -⟩ := (hC7 T hT _ hc2).2 T.numBlocks le_rfl
  have hRL1 : ∀ x ∈ c.stageRing T.numBlocks, x ∈ T.stageField F T.numBlocks := fun x hx => (hOL1 hx).1
  have hRL2 : ∀ x ∈ (chartWithResidueField c kap2).stageRing T.numBlocks, x ∈ T.stageField F T.numBlocks := fun x hx => (hOL2 hx).1
  have hV2 := lam_subset_chartWithResidueField hC10 hT hc hk hV
  rw [chartGood_iff_isGood_restrict hH1.1 hRL1 V hV.1, chartGood_iff_isGood_restrict hH2.1 hRL2 V hV2.1]
  let _ := isLocalRing_of_isDominatedLocalSubring hH1.1
  let _ := isLocalRing_of_isDominatedLocalSubring hH2.1
  have := hN2
  let φ : c.stageRing T.numBlocks →+* (chartWithResidueField c kap2).stageRing T.numBlocks :=
    (Subalgebra.inclusion (ring_le_chartWithResidueField hk.kap_le T.numBlocks)).toRingHom
  have : IsLocalHom φ := ⟨fun a ha => by
    rw [isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hH2.1] at ha
    rw [isUnit_iff_norm_eq_one_of_isDominatedLocalSubring hH1.1]
    exact ha⟩
  let z : (Fin F.valueRank ⊕ {p : T.Index // p.1.val < T.numBlocks}) → c.stageRing T.numBlocks :=
    Sum.elim (fun i => ⟨c.monomial i, chartParam_mem_ring c i _⟩) (fun p => ⟨c.normalizedCoord p.1, uParam_mem_ring c p.1 p.2⟩)
  have hzS : maximalIdeal (c.stageRing T.numBlocks) = Ideal.span (Set.range z) := by
    ext a
    rw [mem_maximalIdeal_iff_norm_lt_one hH1.1, hsp1]
    have : {s' : c.stageRing T.numBlocks | (∃ i, (s' : Ω) = c.monomial i) ∨ ∃ p : T.Index, p.1.val < T.numBlocks ∧ (s' : Ω) = c.normalizedCoord p} =
        Set.range z := by
      ext s'
      constructor
      · rintro (⟨i, hi⟩ | ⟨p, hp, hu⟩)
        · exact ⟨Sum.inl i, Subtype.ext hi.symm⟩
        · exact ⟨Sum.inr ⟨p, hp⟩, Subtype.ext hu.symm⟩
      · rintro ⟨(i | p), rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨p.1, p.2, rfl⟩
    rw [this]
  have hzR : maximalIdeal ((chartWithResidueField c kap2).stageRing T.numBlocks) = Ideal.span (Set.range fun a => φ (z a)) := by
    ext a
    rw [mem_maximalIdeal_iff_norm_lt_one hH2.1, hsp2]
    have : {s' : (chartWithResidueField c kap2).stageRing T.numBlocks | (∃ i, (s' : Ω) = (chartWithResidueField c kap2).monomial i) ∨
        ∃ p : T.Index, p.1.val < T.numBlocks ∧ (s' : Ω) = (chartWithResidueField c kap2).normalizedCoord p} =
        Set.range fun a => φ (z a) := by
      ext s'
      constructor
      · rintro (⟨i, hi⟩ | ⟨p, hp, hu⟩)
        · exact ⟨Sum.inl i, Subtype.ext hi.symm⟩
        · exact ⟨Sum.inr ⟨p, hp⟩, Subtype.ext hu.symm⟩
      · rintro ⟨(i | p), rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨p.1, p.2, rfl⟩
    rw [this]
  refine isGood_iff_of_isLocalHom φ z hzS hzR ?_ _ _ ?_ ?_
  · refine mem_maximalIdeal_of_sum_mem_sq_of_krullDim _ hzR ?_
    rw [hd2, Fintype.card_sum, Fintype.card_fin]
  · intro s; rfl
  · intro h1 r
    rw [mem_maximalIdeal_iff_norm_lt_one hH2.1]
    have h1' : ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1 := by
      intro s hs
      have := (mem_maximalIdeal_iff_norm_lt_one hH1.1 _).1 (h1 ⟨s, hs⟩)
      exact this
    exact norm_derivation_lt_one_chartWithResidueField hC7 hC10 hT hc hk hV h1' ⟨r, hRL2 r r.2⟩ r.2

end Main2

end Foliation.Curves.Local.Uniformization
