module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk32 : stripCertificateChunkCheck30 1 stripCertificate1 8192 = true := by
  decide +kernel

theorem stripCertificate1_chunk33 : stripCertificateChunkCheck30 1 stripCertificate1 8448 = true := by
  decide +kernel

theorem stripCertificate1_chunk34 : stripCertificateChunkCheck30 1 stripCertificate1 8704 = true := by
  decide +kernel

theorem stripCertificate1_chunk35 : stripCertificateChunkCheck30 1 stripCertificate1 8960 = true := by
  decide +kernel

theorem stripCertificate1_chunk36 : stripCertificateChunkCheck30 1 stripCertificate1 9216 = true := by
  decide +kernel

theorem stripCertificate1_chunk37 : stripCertificateChunkCheck30 1 stripCertificate1 9472 = true := by
  decide +kernel

theorem stripCertificate1_chunk38 : stripCertificateChunkCheck30 1 stripCertificate1 9728 = true := by
  decide +kernel

theorem stripCertificate1_chunk39 : stripCertificateChunkCheck30 1 stripCertificate1 9984 = true := by
  decide +kernel

end HalvingLines
