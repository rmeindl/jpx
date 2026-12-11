package io.jenetics.jpx;

public final class VerificationReport {
    private final boolean findingsOnly;
    private int present;
    private int notReproduced;
    private int failed;

    public VerificationReport(boolean findingsOnly) {
        this.findingsOnly = findingsOnly;
    }

    public void section(String title, Action run) {
        System.out.println();
        System.out.println(title);
        try {
            run.run();
        } catch (Exception | AssertionError error) {
            failure("Section stopped before all checks finished", error);
        }
    }

    public void passed(String detail) {
        if (!findingsOnly) {
            line("PASS", detail);
        }
    }

    public void witness(String detail, Witness check) {
        try {
            if (check.reproduces()) {
                ++present;
                line("STILL PRESENT", detail);
            } else {
                ++notReproduced;
                line("NOT REPRODUCED", detail);
            }
        } catch (Exception | AssertionError error) {
            failure(detail, error);
        }
    }

    public boolean finish() {
        System.out.println();
        System.out.printf("Summary: %d still present, %d not reproduced, %d failed checks%n",
            present, notReproduced, failed);
        if (failed > 0) {
            System.out.println("Results are incomplete. See the CHECK FAILED entries above.");
        }
        return failed == 0;
    }

    public static boolean throwsType(Class<? extends Exception> expected, Action action) throws Exception {
        try {
            action.run();
            return false;
        } catch (Exception error) {
            if (expected.isInstance(error)) {
                return true;
            }
            throw error;
        }
    }

    private void failure(String detail, Throwable error) {
        ++failed;
        line("CHECK FAILED", detail);
        System.out.println("    " + error);
    }

    private static void line(String status, String detail) {
        System.out.printf("  %-16s %s%n", "[" + status + "]", detail);
    }

    @FunctionalInterface
    public interface Action {
        void run() throws Exception;
    }

    @FunctionalInterface
    public interface Witness {
        boolean reproduces() throws Exception;
    }
}
