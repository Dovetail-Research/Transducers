# Transducers

A Lean 4 / Mathlib formalisation of stochastic transducers and their interfaces. This library currently follows: 
 1. https://arxiv.org/pdf/2608.20428.

A *transducer* over a linearly ordered time `T` takes a path of actions `T → A` and, from an initial
state, produces a path of states and observations `T → S × O`, via a causal-Markov kernel. Its
*interface* is the law of the observations given the actions, forgetting the states.

## Building

```
lake exe cache get
lake build
```

The toolchain is pinned in `lean-toolchain` (Lean `v4.36.0`), and Mathlib in `lakefile.toml`.
`Transducers.lean` imports every file of the library that should be built.

## Layout

Files directly under `Transducers/` work over a general linearly ordered time `T`. Files under
`Transducers/Nat/` are specific to discrete time `T = ℕ`, where interfaces can be given step by step.

### Foundations

| File | Contents |
| --- | --- |
| `Kernel.lean` | Helpers for Markov kernels; restricting `T`-indexed paths to the past `Set.Iic d` and future `Set.Ioi d` of a time and gluing them back (`restrictIic`, `restrictIoi`, `splitIicIoi`, `padAfter`); the causal-Markov property `Kernel.IsCausalMarkov`. |
| `KernelTheorems.lean` | Small general lemmas on kernels not present in Mathlib. Currently not imported by the library. |
| `Transducer.lean` | The definition of `Transducer T A O`: a causal-Markov kernel from an initial state and an action path to a path of states and observations. |
| `AnticipationFree.lean` | Anticipation-free kernels (`Kernel.AnticipationFree`); the outputs of a transducer up to `d` only depend on the actions up to `d`. |
| `Interface.lean` | Interfaces (`Interface T A O`): anticipation-free Markov kernels from action paths to observation paths. The interface `Transducer.interface t s` of a transducer started in a state. |
| `Reindex.lean` | Reindexing a transducer along a suitable time map (`Transducer.reindex`), and reindexing interfaces compatibly (`Interface.reindex`, `Transducer.interface_reindex`). |

### Homomorphisms and reductions

| File | Contents |
| --- | --- |
| `Hom/Basic.lean` | The maps of a homomorphism (`Transducer.HomData`), shared with approximate homomorphisms; homomorphisms of transducers (`Transducer.Hom`, [1] Definition 2), reductions (`Transducer.IsReduction`), the reduction preorder on transducers and its antisymmetrization `Transducer.Equiv`. |
| `Hom/Interface.lean` | Homomorphisms transport interfaces (`Transducer.Hom.interface_comap`); reductions preserve interfaces (`Transducer.IsReduction.interface_eq`, [1] Observation 1). |

### Approximate homomorphisms

| File | Contents |
| --- | --- |
| `EpsHom/TotalVariation.lean` | Facts on Mathlib's total variation distance `etvDist` (twice that of [1]): pushing forward does not increase it (`MeasureTheory.etvDist_map_le`), and neither does following two measures by the same Markov kernel (`MeasureTheory.etvDist_compProd_le_left`); following a measure by two kernels at distance at most `ε` gives measures at distance at most `ε` (`MeasureTheory.etvDist_compProd_le_right`). |
| `EpsHom/Basic.lean` | ε-homomorphisms up to a horizon `τ` (`Transducer.EpsHom`, [1] Definition 8, which is `τ = 1` in discrete time on `Set.Ioi (0 : ℕ)`); they compose adding their errors (`Transducer.EpsHom.comp`, [1] Proposition 2), and so do ε-reductions (`Transducer.IsEpsReduction.trans`). |
| `EpsHom/Interface.lean` | The worst-case and discounted distances between interfaces (`Interface.tvDistIic`, `Interface.discDist`, [1] Eq. (10), with `τ = 1` in discrete time). Between stationary transducers, the distance up to a horizon is subadditive (`Transducer.HomData.tvDistIic_add_le`), so an ε-homomorphism up to `τ` is an `(n + 1) ε`-homomorphism up to `(n + 1) τ` (`Transducer.EpsHom.tvDistIic_succNsmul_le`), and ε-homomorphisms approximately preserve interfaces (`Transducer.EpsHom.discDist_interface_le`, [1] Theorem 1). |

### Linear transducers

| File | Contents |
| --- | --- |
| `Linear/Basic.lean` | Linear transducers (`LinearTransducer A O`, [1] Definition 3) and the formal series they generate (`LinearTransducer.series`); linear homomorphisms (`LinearTransducer.Hom`), which preserve the series, and linear reductions (`LinearTransducer.IsReduction`, [1] Definition 5). |
| `Linear/Hankel.lean` | The rows of the Hankel matrix of a formal series and its rank (`hankelRow`, `hankelRank`, [1] Definition 4); the Hankel transducer, which generates the series (`LinearTransducer.hankel`); every linear transducer spanned by its reachable vectors reduces to it (`LinearTransducer.isReduction_hankel`, [1] Lemma 1), and it is minimal (`LinearTransducer.hankelRank_le`). |
| `Linear/Contractive.lean` | Contractive linear transducers for a given seminorm (`LinearTransducer.IsContractive`, [1] Definition 9), whose series is bounded by `1`; the prediction norm on the Hankel rows (`predNorm`), for which the Hankel transducer of a series bounded by `1` is contractive (`LinearTransducer.hankel_isContractive`). |

### From interfaces to transducers

| File | Contents |
| --- | --- |
| `HistoryTransducer.lean` | The history transducer of an interface, whose state is the history so far (`Interface.toTransducer`). It needs *future kernels* (`Interface.HasFutureKernels`), which exist over countable time with standard Borel observations (`Interface.hasFutureKernels_of_countable`); so every such interface is the interface of a transducer (`Interface.exists_transducer`). |

### Predictive transducers

| File | Contents |
| --- | --- |
| `Predictive/Basic.lean` | Predictive (`Transducer.IsPredictive`, [1] Definition 6) and deterministic (`Transducer.IsDeterministic`) transducers; deterministic implies predictive; the history transducer is deterministic. |

### Stationary transducers

Stationary transducers run on the positive times `Set.Ioi (0 : T)` of an ordered cancellative
additive monoid `T`. For `T = ℕ` this is the assumption that the transition kernel does not
depend on the time step.

| File | Contents |
| --- | --- |
| `Stationary/Basic.lean` | Stationary transducers (`Transducer.IsStationary`): after every time `d`, the transducer continues as if restarted from the state at `d`. |
| `Stationary/Predictive.lean` | State-predictive transducers (`Transducer.IsStatePredictive`), and their agreement with predictive transducers in the stationary case (`Transducer.IsStationary.isPredictive_iff`). |

### Discrete time (`Nat/`)

| File | Contents |
| --- | --- |
| `Nat/Traj.lean` | Equivariance of Mathlib's Ionescu-Tulcea trajectories (`Kernel.partialTraj`, `Kernel.traj`) under coordinatewise maps. |
| `Nat/StepInterface.lean` | Step interfaces (`StepInterface A O`): the law of the next observation given the history so far. Via Ionescu-Tulcea (see [traj](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Kernel/IonescuTulcea/Traj.html#ProbabilityTheory.Kernel.traj)) they give an `Interface ℕ A O` (`StepInterface.toInterface`). |
| `Nat/Representation.lean` | Conversely, every interface over `ℕ` with standard Borel observations comes from a step interface (`Interface.toStepInterface`). The observations of an anticipation-free kernel at times `< n` only depend on the actions at those times (`Kernel.AnticipationFree.map_restrictFin_eq`). |
| `Nat/InterfaceFuture.lean` | The law of the observations after time `d` given the past (`StepInterface.futureObs`), splitting the observation kernel at `d`. |
| `Nat/Linear/Interface.lean` | The formal series of an interface over `ℕ` (`Interface.series`); linear transducers implementing an interface (`LinearTransducer.Implements`, [1] Definition 3); the Hankel transducer of its series implements it, and is a minimal such transducer ([1] Lemma 1, `LinearTransducer.Implements.isReduction_hankel`), and is contractive for the prediction norm (`Interface.hankel_isContractive`). |
| `Nat/HistoryTransducer.lean` | The history transducer of a step interface (`StepInterface.toTransducer`), with no assumption on the observations; it is deterministic, hence predictive. |

#### The ε-transducer (`Nat/Predictive/`)

| File | Contents |
| --- | --- |
| `Nat/Predictive/Sequences.lean` | Bookkeeping for cutting and gluing finite and infinite sequences (`restrictFin`, `shiftBy`, `splitFin`, `glue`), and translating between `ℕ` and the intervals `Set.Iic d`, `Set.Ioi d`. |
| `Nat/Predictive/Residual.lean` | Finite histories (`FinHist A O`) and residual interfaces (`StepInterface.resid`, [1] Eq. 4), defined via Ionescu-Tulcea for every history; the chain rule; agreement with the conditional definition (`StepInterface.condResid_resid`). |
| `Nat/Predictive/Equivalence.lean` | Predictive equivalence of histories (`StepInterface.histSetoid`), updating classes of histories, and the almost-sure behaviour of runs (`StepInterface.ae_run_eq`). |
| `Nat/Predictive/EpsilonTransducer.lean` | The ε-transducer `E(I)` (`StepInterface.epsTransducer`, [1] Definition 7): it implements `I`, and is deterministic, hence predictive (first part of [1] Proposition 1). |
| `Nat/Predictive/EpsilonMinimal.lean` | Predictive transducers in the literal sense of [1] Definition 6 (`Transducer.IsInterfacePredictive`), and minimality of the ε-transducer: every such transducer implementing `I` reduces to `E(I)` (second part of [1] Proposition 1). |
| `Nat/Predictive/EpsilonStationary.lean` | The ε-transducer, moved to the positive times along `Nat.succOrderIso : n ↦ n + 1`, is stationary (`StepInterface.isStationary_epsTransducer`), so it satisfies the stationarity assumption of [1] Definition 1. More generally, a transducer over `ℕ` that continues after every time as itself restarted is stationary (`Transducer.isStationary_reindexIso_of_restart`). |
| `Nat/Predictive/EpsilonMinimalStationary.lean` | Minimality of the ε-transducer among stationary transducers, with predictive in the sense of `Transducer.IsPredictive`: a stationary predictive transducer is predictive in the sense of [1] Definition 6 (`Transducer.IsPredictive.isInterfacePredictive`), so every such transducer implementing `I` reduces to `E(I)` (`Transducer.IsPredictive.isReduction_epsTransducer`, second part of [1] Proposition 1). |

## Dependencies between files

Each file and the library files it imports directly:

| File | Imports |
| --- | --- |
| `Transducer` | `Kernel` |
| `AnticipationFree` | `Transducer` |
| `Interface` | `AnticipationFree` |
| `Reindex` | `Interface` |
| `Hom/Basic` | `Transducer` |
| `Hom/Interface` | `Hom/Basic`, `Interface` |
| `EpsHom/TotalVariation` | — |
| `EpsHom/Basic` | `Hom/Basic`, `EpsHom/TotalVariation` |
| `EpsHom/Interface` | `EpsHom/Basic`, `Stationary/Predictive` |
| `Linear/Basic` | — |
| `Linear/Hankel` | `Linear/Basic` |
| `Linear/Contractive` | `Linear/Hankel` |
| `HistoryTransducer` | `Interface` |
| `Predictive/Basic` | `HistoryTransducer` |
| `Stationary/Basic` | `Interface` |
| `Stationary/Predictive` | `Stationary/Basic`, `Predictive/Basic` |
| `Nat/StepInterface` | `Nat/Traj`, `Interface` |
| `Nat/Representation` | `Nat/StepInterface` |
| `Nat/InterfaceFuture` | `Nat/StepInterface` |
| `Nat/Linear/Interface` | `Linear/Contractive`, `Nat/Representation` |
| `Nat/HistoryTransducer` | `Nat/InterfaceFuture`, `Predictive/Basic` |
| `Nat/Predictive/Sequences` | `Nat/Representation` |
| `Nat/Predictive/Residual` | `Nat/InterfaceFuture`, `Nat/Predictive/Sequences` |
| `Nat/Predictive/Equivalence` | `Nat/Predictive/Residual` |
| `Nat/Predictive/EpsilonTransducer` | `Nat/Predictive/Equivalence`, `Predictive/Basic` |
| `Nat/Predictive/EpsilonMinimal` | `Nat/Predictive/EpsilonTransducer`, `Hom/Basic` |
| `Nat/Predictive/EpsilonStationary` | `Nat/Predictive/EpsilonTransducer`, `Stationary/Basic`, `Reindex` |
| `Nat/Predictive/EpsilonMinimalStationary` | `Nat/Predictive/EpsilonMinimal`, `Nat/Predictive/EpsilonStationary`, `Stationary/Predictive` |
