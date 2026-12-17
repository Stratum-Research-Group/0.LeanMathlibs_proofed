import Desingularization.SemistableReduction.TaylorPolydiscs.LimitGaussPoint
open scoped TensorProduct Topology
open Filter Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {Kh : Subfield G.E} {l : ℝ}
  {ι : Type u} {U : Ultrafilter ι} {zf : ι → (G.E ⊗[Kh] G.E → ℝ)} {Rz : ∀ α, Realization Kh l (zf α)}
  (D : Ultralimit (fun α => (Rz α).H) U)

def Ultralimit.firstEmbeddings : G.E →+* D.R := D.ofContractingFamily (fun α => (Rz α).ι₁) (fun α x => ((Rz α).iso.1 x).le)

def Ultralimit.secondEmbeddings : G.E →+* D.R := D.ofContractingFamily (fun α => (Rz α).ι₂) (fun α x => ((Rz α).iso.2 x).le)

def Ultralimit.gaussPointFamily : Fin j → D.R := D.vecOfBounded (fun α => (Rz α).x) l (fun α m => ((Rz α).gauss.1 m).le)

def Ultralimit.closedLimitSubfield : Subfield D.S := (D.limitSubfield (fun α => (Rz α).baseSubfield)).topologicalClosure

lemma Ultralimit.firstEmbeddings_mem_boundedFamiliesIn (a : G.E) : D.firstEmbeddings a ∈ D.boundedFamiliesIn (fun α => (Rz α).baseSubfield) :=
  fun α => ((Rz α).mem a).1

lemma Ultralimit.secondEmbeddings_mem_boundedFamiliesIn (a : G.E) : D.secondEmbeddings a ∈ D.boundedFamiliesIn (fun α => (Rz α).baseSubfield) :=
  fun α => ((Rz α).mem a).2

def Ultralimit.limitRealization (hC : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) (hl0 : 0 ≤ l) {z : G.E ⊗[Kh] G.E → ℝ} (hz : Tendsto zf (U : Filter ι) (𝓝 z)) :
    Realization Kh l z where
  H := D.S
  baseSubfield := D.closedLimitSubfield
  isAlgClosed_baseSubfield := hC D.S (D.limitSubfield _) D.closedLimitSubfield (D.isAlgClosed_limitSubfield _ fun α => (Rz α).isAlgClosed_baseSubfield) rfl
  isClosed_baseSubfield := Subfield.isClosed_topologicalClosure _
  ι₁ := D.φ.comp D.firstEmbeddings
  ι₂ := D.φ.comp D.secondEmbeddings
  iso := ⟨fun a => D.norm_toLimit_ofContractingFamily _ (fun α x => (Rz α).iso.1 x) a, fun a => D.norm_toLimit_ofContractingFamily _ (fun α x => (Rz α).iso.2 x) a⟩
  mem := fun a => ⟨Subfield.le_topologicalClosure _ (D.mem_limitSubfield.2 ⟨_, D.firstEmbeddings_mem_boundedFamiliesIn a, rfl⟩),
    Subfield.le_topologicalClosure _ (D.mem_limitSubfield.2 ⟨_, D.secondEmbeddings_mem_boundedFamiliesIn a, rfl⟩)⟩
  agree := fun a ha => congrArg D.φ (Subtype.ext (funext fun α => (Rz α).agree a ha))
  real := fun n a b => by
    simp only [RingHom.comp_apply, ← map_mul, ← map_sum]
    symm
    refine D.norm_toLimit_eq_of_tendsto ?_
    have h := tendsto_pi_nhds.1 hz (∑ i, a i ⊗ₜ b i)
    refine h.congr fun α => ?_
    rw [(Rz α).real]
    congr 1
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  x := fun m => D.φ (D.gaussPointFamily m)
  gauss := D.isGaussPoint_toLimit_vecOfBounded hl0 (fun α m => (Rz α).gauss.1 m) (fun α => (Rz α).gauss)

end Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates
