import Desingularization.SemistableReduction.LevelSubgroups.CoeffNormBounds
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {P : Type u} [CommRing P] {p : ℕ} [Fact p.Prime] [CharP P p]

instance instCharPPowerSeries : CharP (PowerSeries P) p :=
  charP_of_injective_algebraMap (R := P) (A := PowerSeries P)
    (fun a b h => PowerSeries.C_injective (by simpa using h)) p

lemma coeff_pow_char_pow_eq_zero (f : PowerSeries P) (N n : ℕ) (h0 : 0 < n) (hn : n < p ^ N) :
    PowerSeries.coeff n (f ^ p ^ N) = 0 := by
  rw [PowerSeries.eq_X_mul_shift_add_const f, add_pow_char_pow, mul_pow, map_add,
    PowerSeries.coeff_X_pow_mul', if_neg (by omega), ← map_pow, PowerSeries.coeff_C, if_neg h0.ne',
    add_zero]

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j} (B : FormalGaFlow U)

noncomputable def hasseDerivative (n : ℕ) (y : U.AA) : U.AA := ⟨PowerSeries.coeff n (B.ψ y), (B.mem y n).1⟩

@[simp] lemma coe_hasseDerivative (n : ℕ) (y : U.AA) : (hasseDerivative B n y : P) = PowerSeries.coeff n (B.ψ y) := rfl

lemma coeff_flow_hasseDerivative (n l : ℕ) (y : U.AA) :
    PowerSeries.coeff l (B.ψ (hasseDerivative B n y)) = ((l + n).choose l : P) * PowerSeries.coeff (l + n) (B.ψ y) :=
  B.iter y l n

lemma norm_coeff_flow_le (n : ℕ) (y : U.AA) : ‖PowerSeries.coeff n (B.ψ y)‖ ≤ ‖(y : P)‖ := (B.mem y n).2

lemma norm_coeff_flow_sub_le (n : ℕ) (y z : U.AA) :
    ‖PowerSeries.coeff n (B.ψ y) - PowerSeries.coeff n (B.ψ z)‖ ≤ ‖(y : P) - z‖ := by
  have := norm_coeff_flow_le B n (y - z)
  rwa [map_sub, map_sub] at this

lemma coeff_flow_zero (n : ℕ) : PowerSeries.coeff n (B.ψ 0) = 0 := by rw [map_zero, map_zero]

def IsKilledByHasseDerivatives (N : ℕ) (y : U.AA) : Prop := ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0

lemma mem_flowInvariants_iff (N : ℕ) (z : P) : z ∈ B.flowInvariants N ↔ ∃ h : z ∈ U.AA, IsKilledByHasseDerivatives B N ⟨z, h⟩ := by
  constructor
  · rintro ⟨y, rfl, hy⟩; exact ⟨y.2, hy⟩
  · rintro ⟨h, hy⟩; exact ⟨⟨z, h⟩, rfl, hy⟩

lemma isKilledByHasseDerivatives_mul {N : ℕ} {y y' : U.AA} (hy : IsKilledByHasseDerivatives B N y) (hy' : IsKilledByHasseDerivatives B N y') : IsKilledByHasseDerivatives B N (y * y') := by
  intro n h0 hn
  rw [map_mul, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = n := by simpa using hx
  by_cases h1 : x.1 = 0
  · rw [hy' x.2 (by omega) (by omega), mul_zero]
  · rw [hy x.1 (by omega) (by omega), zero_mul]

lemma isKilledByHasseDerivatives_add {N : ℕ} {y y' : U.AA} (hy : IsKilledByHasseDerivatives B N y) (hy' : IsKilledByHasseDerivatives B N y') : IsKilledByHasseDerivatives B N (y + y') := by
  intro n h0 hn; rw [map_add, map_add, hy n h0 hn, hy' n h0 hn, add_zero]

lemma isKilledByHasseDerivatives_neg {N : ℕ} {y : U.AA} (hy : IsKilledByHasseDerivatives B N y) : IsKilledByHasseDerivatives B N (-y) := by
  intro n h0 hn; rw [map_neg, map_neg, hy n h0 hn, neg_zero]

lemma isKilledByHasseDerivatives_one (N : ℕ) : IsKilledByHasseDerivatives B N 1 := by
  intro n h0 _; rw [map_one, PowerSeries.coeff_one, if_neg h0.ne']

lemma isKilledByHasseDerivatives_zero (N : ℕ) : IsKilledByHasseDerivatives B N 0 := by
  intro n _ _; exact coeff_flow_zero B n

def kernelSubring (N : ℕ) : Subring P where
  carrier := B.flowInvariants N
  mul_mem' := by
    intro a b ha hb
    obtain ⟨ha, ha'⟩ := (mem_flowInvariants_iff B N a).1 ha
    obtain ⟨hb, hb'⟩ := (mem_flowInvariants_iff B N b).1 hb
    exact (mem_flowInvariants_iff B N _).2 ⟨U.AA.mul_mem ha hb, isKilledByHasseDerivatives_mul B ha' hb'⟩
  one_mem' := (mem_flowInvariants_iff B N 1).2 ⟨U.AA.one_mem, isKilledByHasseDerivatives_one B N⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨ha, ha'⟩ := (mem_flowInvariants_iff B N a).1 ha
    obtain ⟨hb, hb'⟩ := (mem_flowInvariants_iff B N b).1 hb
    exact (mem_flowInvariants_iff B N _).2 ⟨U.AA.add_mem ha hb, isKilledByHasseDerivatives_add B ha' hb'⟩
  zero_mem' := (mem_flowInvariants_iff B N 0).2 ⟨U.AA.zero_mem, isKilledByHasseDerivatives_zero B N⟩
  neg_mem' := by
    intro a ha
    obtain ⟨ha, ha'⟩ := (mem_flowInvariants_iff B N a).1 ha
    exact (mem_flowInvariants_iff B N _).2 ⟨U.AA.neg_mem ha, isKilledByHasseDerivatives_neg B ha'⟩

lemma coe_kernelSubring (N : ℕ) : ((kernelSubring B N : Subring P) : Set P) = B.flowInvariants N := rfl

lemma mem_kernelSubring {N : ℕ} {y : U.AA} : (y : P) ∈ kernelSubring B N ↔ IsKilledByHasseDerivatives B N y := by
  show (y : P) ∈ B.flowInvariants N ↔ _
  rw [mem_flowInvariants_iff]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.2, h⟩⟩

lemma kernelSubring_le_affinoidRing (N : ℕ) : kernelSubring B N ≤ U.AA := fun z hz => ((mem_flowInvariants_iff B N z).1 hz).1

lemma pow_mem_kernelSubring (N : ℕ) (y : U.AA) : (y : P) ^ p ^ N ∈ kernelSubring B N := by
  have : ((y ^ p ^ N : U.AA) : P) = (y : P) ^ p ^ N := by simp
  rw [← this, mem_kernelSubring]
  intro n h0 hn
  rw [map_pow]; exact coeff_pow_char_pow_eq_zero _ N n h0 hn

lemma embedding_mem_kernelSubring (N : ℕ) (g : K) : η g ∈ kernelSubring B N := by
  have : ((⟨η g, U.hL g⟩ : U.AA) : P) = η g := rfl
  rw [← this, mem_kernelSubring]
  intro n h0 _
  rw [B.flow_embedding, PowerSeries.coeff_C, if_neg h0.ne']

lemma coeff_flow_eq_zero_of_not_dvd {N : ℕ} {y : U.AA} (hy : IsKilledByHasseDerivatives B N y) {n : ℕ} (hn : ¬ p ^ N ∣ n) :
    PowerSeries.coeff n (B.ψ y) = 0 := by
  have hq : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  set r := n % p ^ N
  set a := n / p ^ N
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have hrq : r < p ^ N := Nat.mod_lt _ hq
  have hdr : hasseDerivative B r y = 0 := Subtype.ext (by rw [coe_hasseDerivative, hy r hr0 hrq]; rfl)
  have h := coeff_flow_hasseDerivative B r (a * p ^ N) y
  rw [hdr, coeff_flow_zero] at h
  have hn' : a * p ^ N + r = n := by rw [mul_comm]; exact Nat.div_add_mod n (p ^ N)
  have hch : ((a * p ^ N + r).choose (a * p ^ N) : P) = 1 := by
    rw [Nat.choose_symm_add]; exact cast_choose_mul_pow_add_eq_one p N a r hrq
  rw [hch, one_mul, hn'] at h
  exact h.symm

lemma isKilledByHasseDerivatives_hasseDerivative {N : ℕ} {y : U.AA} (hy : IsKilledByHasseDerivatives B N y) (n : ℕ) : IsKilledByHasseDerivatives B N (hasseDerivative B n y) := by
  intro l h0 hl
  by_cases hdn : p ^ N ∣ n
  · rw [coeff_flow_hasseDerivative, coeff_flow_eq_zero_of_not_dvd B hy (n := l + n), mul_zero]
    intro h
    have := (Nat.dvd_add_right hdn).1 (by rwa [add_comm] at h)
    exact absurd (Nat.le_of_dvd h0 this) (by omega)
  · have hdr : hasseDerivative B n y = 0 := Subtype.ext (by rw [coe_hasseDerivative, coeff_flow_eq_zero_of_not_dvd B hy hdn]; rfl)
    rw [hdr]; exact coeff_flow_zero B l

lemma isClosed_kernelSubring (N : ℕ) : IsClosed ((kernelSubring B N : Subring P) : Set P) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have hzA : z ∈ U.AA := by
    have := closure_mono (s := ((kernelSubring B N : Subring P) : Set P)) (t := (U.AA : Set P))
      (fun w hw => kernelSubring_le_affinoidRing B N hw) hz
    rwa [U.aff.2.1.closure_eq] at this
  refine (mem_flowInvariants_iff B N z).2 ⟨hzA, fun n h0 hn => ?_⟩
  by_contra hne
  have hpos : 0 < ‖PowerSeries.coeff n (B.ψ ⟨z, hzA⟩)‖ := norm_pos_iff.2 hne
  obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.1 hz _ hpos
  obtain ⟨hwA, hw'⟩ := (mem_flowInvariants_iff B N w).1 hw
  have h1 := norm_coeff_flow_sub_le B n ⟨z, hzA⟩ ⟨w, hwA⟩
  rw [hw' n h0 hn, sub_zero] at h1
  rw [dist_eq_norm] at hdw
  exact lt_irrefl _ (lt_of_le_of_lt h1 hdw)

end

end Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel
